#!/usr/bin/env python3
"""End-to-end verification suite for R2 Leaf-92 Lake/CI build & README fix (Task 4b)."""

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]
ORIG = ROOT / "upstream_orig"
VERIFY_YML = ROOT / ".github" / "workflows" / "verify.yml"
HODGE_README = ROOT / "papers" / "hodge-conjecture" / "README.md"
L92_DIR = ROOT / "papers" / "hodge-conjecture" / "leaf-92-cycle-samples"
PATCH_FILE = ROOT / "r2-l92-ci.patch"

DEFAULT_LAKE_4331 = Path(r"V:\elan\toolchains\leanprover--lean4---v4.33.1\bin\lake.exe")
DEFAULT_LEAN_4331 = Path(r"V:\elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe")
DEFAULT_L92_STAGE = Path(r"V:\hodge-work\r2-l92-build")
DEFAULT_V_TMP = Path(r"V:\hodge-work\temp")
DEFAULT_V_CACHE = Path(r"V:\hodge-work\cache")

EXPECTED_L92_MODULES = [
    "OMAStatements.S_wp_hodge_conjecture",
    "Reductions",
    "Prune",
    "Grid",
    "Finite",
    "Bridge",
    "Assemble",
    "Transport",
    "Variation",
    "Path",
    "Witness",
]

EXPECTED_THEOREMS = {
    "LeafBridge.Prune",
    "LeafBridge.Grid",
    "LeafBridge.avg_of_rank",
    "LeafBridge.avg_of_factor",
    "LeafBridge.exists_loss",
    "LeafBridge.robust_of_cycle",
    "LeafBridge.finite_obstruction_of_cycle",
    "LeafBridge.period_move",
    "LeafBridge.samples_of_fine",
    "LeafBridge.finite_obstruction_of_fine",
}

_OLEAN_READ_ERR_RE = re.compile(
    r"error:.*failed to read file '([^']+\.olean(?:\.server|\.private)?)'"
)


def preferred_temp_dir() -> str | None:
    if os.name == "nt" and DEFAULT_V_TMP.is_dir():
        return str(DEFAULT_V_TMP)
    return None


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def is_win32_olean_aslr_collision(returncode: int, output: str) -> bool:
    if os.name != "nt" or returncode == 0:
        return False
    matches = list(_OLEAN_READ_ERR_RE.finditer(output))
    if not matches:
        return False
    return all(Path(m.group(1)).is_file() and Path(m.group(1)).stat().st_size > 0 for m in matches)


def run_resilient(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 300,
    max_attempts: int = 8,
) -> tuple[subprocess.CompletedProcess[str], int]:
    for attempt in range(1, max_attempts + 1):
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        out = proc.stdout + proc.stderr
        if proc.returncode == 0 or not is_win32_olean_aslr_collision(proc.returncode, out):
            return proc, attempt
    return proc, max_attempts


def extract_l92_ci_audit_script(workflow_text: str) -> str:
    m = re.search(
        r"lean-hodge-leaf-92-cycle-samples:.*?python3 - <<'EOF'\n(.*?)\n\s*EOF",
        workflow_text,
        flags=re.S,
    )
    if not m:
        raise AssertionError("Could not locate Leaf92CycleSamples Python audit script in verify.yml")
    lines = m.group(1).splitlines()
    indent = min(len(ln) - len(ln.lstrip()) for ln in lines if ln.strip())
    return "\n".join(ln[indent:] for ln in lines) + "\n"


class TestR2L92CI(unittest.TestCase):
    def test_01_upstream_pristine_digests(self) -> None:
        expected = {
            ".github/workflows/verify.yml": (25799, "6bcbffd742feda977e0b2f6e1c50b8a41be62828"),
            "papers/hodge-conjecture/README.md": (31915, "289ba926f01f5971e1d8eedbe80ceacc93193043"),
            "papers/hodge-conjecture/leaf-92-cycle-samples/replay.txt": (
                1141,
                "e388ff2cec25066d02749b8c49492227575d543f",
            ),
            "papers/hodge-conjecture/leaf-92-cycle-samples/verify.py": (
                1994,
                "b0ab8b4a23bbaccccf1e0453ce3790a6358e10a8",
            ),
            "papers/hodge-conjecture/leaf-92-cycle-samples/Witness.lean": (
                6966,
                "f74898e17d5e49f2071c1f996a918d21a79a6f04",
            ),
        }
        for rel, (size, sha1) in expected.items():
            raw = (ORIG / rel).read_bytes()
            self.assertEqual(len(raw), size, rel)
            self.assertEqual(git_blob_sha1(raw), sha1, rel)

    def test_02_r2_hygiene_and_readme_pr_disposition(self) -> None:
        checked_paths = [
            VERIFY_YML,
            HODGE_README,
            *[p for p in sorted(L92_DIR.rglob("*")) if p.is_file()],
        ]
        self.assertEqual(len(list(L92_DIR.rglob("*.lean"))), 11)
        for p in checked_paths:
            raw = p.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {p}")
            self.assertTrue(raw.endswith(b"\n"), f"Missing trailing newline in {p}")
            text = raw.decode("utf-8")
            if p != VERIFY_YML:
                self.assertNotIn("/Users/", text, f"Path leak /Users/ in {p}")
                self.assertNotIn("/tmp/", text, f"Path leak /tmp/ in {p}")
            if p.suffix == ".md":
                self.assertNotIn("\\operatorname{", text, f"Disallowed \\operatorname macro in {p}")
            if p.suffix == ".lean":
                stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
                stripped = re.sub(r"--[^\n]*", "", stripped)
                for kw in ("sorry", "admit", "native_decide"):
                    self.assertIsNone(re.search(rf"\b{kw}\b", stripped), f"Forbidden {kw} in {p}")
                self.assertIsNone(re.search(r"^\s*axiom\b", stripped, flags=re.M), f"Custom axiom in {p}")

        readme_text = HODGE_README.read_text(encoding="utf-8")
        self.assertNotIn("The 20 entries below link to merged upstream proofs.", readme_text)
        self.assertIn("**19 are merged**", readme_text)
        self.assertIn("#408771", readme_text)
        self.assertIn("`OPEN` / pre-empted", readme_text)
        self.assertIn("#406692", readme_text)
        pr_rows = re.findall(r"^\|\s*\[#(\d+)\]", readme_text, flags=re.M)
        self.assertEqual(len(pr_rows), 20)
        self.assertIn("408771", pr_rows)

    def test_03_lake_config_and_ci_workflow_schema(self) -> None:
        tc = (L92_DIR / "lean-toolchain").read_text(encoding="utf-8")
        self.assertEqual(tc, "leanprover/lean4:v4.33.1\n")

        lake_cfg = tomllib.loads((L92_DIR / "lakefile.toml").read_text(encoding="utf-8"))
        self.assertEqual(lake_cfg["name"], "leaf_92_cycle_samples")
        self.assertEqual(lake_cfg["defaultTargets"], ["Leaf92CycleSamples"])
        reqs = lake_cfg["require"]
        self.assertEqual(len(reqs), 1)
        self.assertEqual(reqs[0]["name"], "mathlib")
        self.assertEqual(reqs[0]["scope"], "leanprover-community")
        self.assertEqual(reqs[0]["rev"], "v4.33.1")
        libs = lake_cfg["lean_lib"]
        self.assertEqual(len(libs), 1)
        self.assertEqual(libs[0]["name"], "Leaf92CycleSamples")
        self.assertEqual(libs[0]["roots"], EXPECTED_L92_MODULES)

        manifest = json.loads((L92_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["name"], "leaf_92_cycle_samples")
        mathlib_pkg = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        self.assertEqual(mathlib_pkg["rev"], "0df444a360eaa60ab8c11dca51a86af692955474")
        self.assertEqual(mathlib_pkg["inputRev"], "v4.33.1")

        wf = VERIFY_YML.read_text(encoding="utf-8")
        self.assertIn("lean-hodge-leaf-92-cycle-samples:", wf)
        self.assertIn("working-directory: papers/hodge-conjecture/leaf-92-cycle-samples", wf)
        self.assertIn("lake exe cache get", wf)
        self.assertIn("lake build Leaf92CycleSamples", wf)
        for mod in EXPECTED_L92_MODULES:
            self.assertIn(mod, wf)
        for thm in EXPECTED_THEOREMS:
            self.assertIn(f'"{thm}"', wf)

    def test_04_patch_applies_cleanly_to_pristine_upstream(self) -> None:
        self.assertTrue(PATCH_FILE.is_file())
        self.assertNotIn(b"\r\n", PATCH_FILE.read_bytes())
        git_exe = shutil.which("git")
        self.assertIsNotNone(git_exe)
        with tempfile.TemporaryDirectory(prefix="r2-l92-patch-", dir=preferred_temp_dir()) as tmp:
            troot = Path(tmp)
            subprocess.run([git_exe, "init"], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "config", "core.autocrlf", "false"], cwd=troot, check=True, capture_output=True)
            for src in ORIG.rglob("*"):
                if src.is_file():
                    rel = src.relative_to(ORIG)
                    dst = troot / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(src.read_bytes())
            subprocess.run([git_exe, "apply", "--check", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "apply", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            for rel in (
                Path(".github/workflows/verify.yml"),
                Path("papers/hodge-conjecture/README.md"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/lean-toolchain"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/lakefile.toml"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/lake-manifest.json"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/geometry/FINE.md"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/geometry/GEOMETRIC.md"),
                Path("papers/hodge-conjecture/leaf-92-cycle-samples/geometry/UNIFORM.md"),
            ):
                self.assertEqual((troot / rel).read_bytes(), (ROOT / rel).read_bytes(), str(rel))

    def test_05_ci_axiom_audit_script_positive_and_negative_cases(self) -> None:
        wf = VERIFY_YML.read_text(encoding="utf-8")
        script_src = extract_l92_ci_audit_script(wf)
        replay_log = (L92_DIR / "replay.txt").read_text(encoding="utf-8")

        with tempfile.TemporaryDirectory(prefix="r2-l92-audit-", dir=preferred_temp_dir()) as tmp:
            tdir = Path(tmp)
            log_file = tdir / "l92_build.log"
            adapted_script = script_src.replace('"/tmp/l92_build.log"', repr(str(log_file)))
            runner = tdir / "audit_runner.py"
            runner.write_text(adapted_script, encoding="utf-8")

            # Positive case 1: replay.txt log
            log_file.write_text(replay_log, encoding="utf-8")
            ok_proc = subprocess.run([sys.executable, "-B", str(runner)], capture_output=True, text=True)
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stdout + ok_proc.stderr)
            self.assertIn("Leaf92CycleSamples axiom audit OK: all 10 pinned theorems", ok_proc.stdout)

            # Positive case 2: Lake-formatted build log (`info: File.lean:line:col:`) including earlier quoted text
            lake_prefixed_lines = []
            for idx, ln in enumerate(replay_log.splitlines(), start=1):
                if ln.startswith("'LeafBridge."):
                    prefix = "info: Witness.lean:155:0: [note 'ok'] " if idx % 2 == 0 else "info: Prune.lean:237:0: "
                    lake_prefixed_lines.append(prefix + ln)
                else:
                    lake_prefixed_lines.append(f"ℹ [{3408 + idx}/3420] {ln}")
            log_file.write_text("\n".join(lake_prefixed_lines) + "\n", encoding="utf-8")
            lake_ok_proc = subprocess.run([sys.executable, "-B", str(runner)], capture_output=True, text=True)
            self.assertEqual(lake_ok_proc.returncode, 0, lake_ok_proc.stdout + lake_ok_proc.stderr)
            self.assertIn("Leaf92CycleSamples axiom audit OK: all 10 pinned theorems", lake_ok_proc.stdout)

            # Negative case 1: empty build log
            log_file.write_text("", encoding="utf-8")
            empty_proc = subprocess.run([sys.executable, "-B", str(runner)], capture_output=True, text=True)
            self.assertNotEqual(empty_proc.returncode, 0)

            # Negative case 2: missing theorem
            missing_log = "\n".join(
                ln for ln in replay_log.splitlines() if "finite_obstruction_of_fine" not in ln
            )
            log_file.write_text(missing_log, encoding="utf-8")
            miss_proc = subprocess.run([sys.executable, "-B", str(runner)], capture_output=True, text=True)
            self.assertNotEqual(miss_proc.returncode, 0)
            self.assertIn("Missing expected Leaf92CycleSamples", miss_proc.stdout)

            # Negative case 3: non-standard axiom (sorryAx)
            bad_ax_log = replay_log.replace(
                "[propext, Classical.choice, Quot.sound]",
                "[propext, sorryAx, Classical.choice, Quot.sound]",
                1,
            )
            log_file.write_text(bad_ax_log, encoding="utf-8")
            bad_proc = subprocess.run([sys.executable, "-B", str(runner)], capture_output=True, text=True)
            self.assertNotEqual(bad_proc.returncode, 0)
            self.assertIn("non-standard axioms", bad_proc.stdout)

    def test_06_local_lean_4_33_1_lake_build_leanchecker_and_controls(self) -> None:
        lake = Path(os.environ.get("LAKE_4331_EXE", str(DEFAULT_LAKE_4331)))
        lean = Path(os.environ.get("LEAN_4331_EXE", str(DEFAULT_LEAN_4331)))
        stage = Path(os.environ.get("L92_STAGE_DIR", str(DEFAULT_L92_STAGE)))
        self.assertTrue(lake.is_file(), f"Lake 4.33.1 not found at {lake}")
        self.assertTrue(lean.is_file(), f"Lean 4.33.1 not found at {lean}")
        self.assertTrue((stage / ".lake" / "packages" / "mathlib").is_dir(), f"Missing staged Mathlib in {stage}")

        # Sync our exact package configs into V:\hodge-work\r2-l92-build only if changed
        for cfg in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            desired = (L92_DIR / cfg).read_bytes()
            target_cfg = stage / cfg
            if not target_cfg.is_file() or target_cfg.read_bytes() != desired:
                target_cfg.write_bytes(desired)

        env = {
            **os.environ,
            "ELAN_HOME": str(lean.parents[3]),
            "PATH": str(lean.parent) + os.pathsep + os.environ.get("PATH", ""),
            "TEMP": str(DEFAULT_V_TMP),
            "TMP": str(DEFAULT_V_TMP),
            "XDG_CACHE_HOME": str(DEFAULT_V_CACHE),
            "MATHLIB_CACHE_DIR": str(DEFAULT_V_CACHE / "mathlib"),
        }

        build_proc, _ = run_resilient(
            [str(lake), "build", "Leaf92CycleSamples"],
            cwd=stage,
            env=env,
            timeout=300,
        )
        build_out = build_proc.stdout + build_proc.stderr
        self.assertEqual(build_proc.returncode, 0, f"lake build failed:\n{build_out}")

        for mod in EXPECTED_L92_MODULES:
            rel_olean = Path(*mod.split(".")).with_suffix(".olean")
            self.assertTrue(
                (stage / ".lake" / "build" / "lib" / "lean" / rel_olean).is_file(),
                f"Missing compiled .olean for {mod}",
            )

        # Resolve LEAN_PATH once via `lake env` and replay all 11 modules in isolated processes
        lean_path_proc = subprocess.run(
            [str(lake), "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
            cwd=stage,
            env=env,
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        leanchecker_exe = lean.parent / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        self.assertTrue(leanchecker_exe.is_file(), f"Missing {leanchecker_exe}")
        chk_env = {**env, "LEAN_PATH": lean_path_proc.stdout.strip()}

        def replay_one(mod: str) -> tuple[str, int, str]:
            cproc, _ = run_resilient(
                [str(leanchecker_exe), "-v", mod],
                cwd=stage,
                env=chk_env,
                timeout=240,
            )
            return mod, cproc.returncode, cproc.stdout + cproc.stderr

        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(replay_one, EXPECTED_L92_MODULES))
        for mod, rc, chk_out in results:
            self.assertEqual(rc, 0, f"leanchecker {mod} failed:\n{chk_out}")
            self.assertIn(f"replaying {mod}", chk_out)

        # Also replay both exact finite geometry control scripts in leaf-92-cycle-samples/geometry/
        for ctrl in ("plane_control", "uniform_control"):
            py_file = L92_DIR / "geometry" / f"{ctrl}.py"
            txt_file = L92_DIR / "geometry" / f"{ctrl}.txt"
            cproc = subprocess.run(
                [sys.executable, "-IB", str(py_file)],
                cwd=L92_DIR,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(cproc.returncode, 0, cproc.stderr)
            self.assertEqual(cproc.stdout, txt_file.read_text(encoding="utf-8"), ctrl)


if __name__ == "__main__":
    unittest.main()
