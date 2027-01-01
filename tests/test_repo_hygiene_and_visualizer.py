#!/usr/bin/env python3
"""Cross-repository non-Lean receipt, LF/patch hygiene, and GitHub Pages visualizer
integrity verification suite (runs on both ubuntu-latest and windows-latest CI).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TASKS_DIR = REPO_ROOT / "tasks"
DOCS_DIR = REPO_ROOT / "docs"
VIZ_DIR = DOCS_DIR / "visualizers"

ALL_PACKAGES = (
    "01-wst-kalmar-primegrid",
    "02-wst-hodge-rankdata",
    "03-w8-exact-qi",
    "04a-wst-spanning-assembly",
    "04b-r2-l92-ci",
    "05-wst-cb1-tame",
    "06-w8-k22-and-picard-fuchs",
)


def _git_blob_sha1(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()


class TestReceiptsAndPatchHygiene(unittest.TestCase):
    """Verify SHA-256 / Git-blob-SHA1 receipt bindings and LF hygiene across all 7 packages."""

    def test_01_all_verification_receipts_match_disk_exactly(self) -> None:
        for pkg_name in ALL_PACKAGES:
            pkg_dir = TASKS_DIR / pkg_name
            receipt_path = pkg_dir / "VERIFICATION_RECEIPT.json"
            self.assertTrue(receipt_path.is_file(), f"Missing receipt in {pkg_name}")
            raw_receipt = receipt_path.read_bytes()
            self.assertNotIn(b"\r\n", raw_receipt, f"CRLF in {pkg_name}/VERIFICATION_RECEIPT.json")
            receipt = json.loads(raw_receipt.decode("utf-8"))
            self.assertIn("files", receipt, f"No 'files' section in {pkg_name} receipt")
            for rel_str, meta in receipt["files"].items():
                fpath = pkg_dir / rel_str
                self.assertTrue(fpath.is_file(), f"Missing file {pkg_name}/{rel_str}")
                data = fpath.read_bytes()
                self.assertNotIn(b"\r\n", data, f"CRLF in {pkg_name}/{rel_str}")
                self.assertEqual(len(data), meta["bytes"], f"Byte mismatch: {pkg_name}/{rel_str}")
                self.assertEqual(
                    hashlib.sha256(data).hexdigest(),
                    meta["sha256"],
                    f"SHA-256 mismatch: {pkg_name}/{rel_str}",
                )
                self.assertEqual(
                    _git_blob_sha1(data),
                    meta["git_blob_sha1"],
                    f"Git blob SHA-1 mismatch: {pkg_name}/{rel_str}",
                )

    def test_02_patch_files_are_lf_and_apply_to_pristine_upstream_orig(self) -> None:
        patch_targets = [
            ("01-wst-kalmar-primegrid", "wst-kalmar-primegrid.patch", "upstream_orig"),
            ("02-wst-hodge-rankdata", "wst-hodge-rankdata.patch", "upstream_orig"),
            ("04a-wst-spanning-assembly", "wst-spanning-assembly.patch", "upstream_orig"),
            ("04b-r2-l92-ci", "r2-l92-ci.patch", "upstream_orig"),
            ("05-wst-cb1-tame", "wst-cb1-tame.patch", "upstream_orig"),
        ]
        for pkg_name, patch_name, orig_rel in patch_targets:
            pkg_dir = TASKS_DIR / pkg_name
            patch_path = pkg_dir / patch_name
            self.assertTrue(patch_path.is_file(), f"Missing patch {pkg_name}/{patch_name}")
            raw_patch = patch_path.read_bytes()
            self.assertNotIn(b"\r\n", raw_patch, f"CRLF in {pkg_name}/{patch_name}")
            orig_dir = pkg_dir / orig_rel
            self.assertTrue(orig_dir.is_dir(), f"Missing {orig_rel} in {pkg_name}")
            with tempfile.TemporaryDirectory(prefix=f"ci-patch-{pkg_name}-") as tmp:
                repo = pathlib.Path(tmp) / "repo"
                shutil.copytree(orig_dir, repo)
                subprocess.run(["git", "init", "-q"], cwd=str(repo), check=True)
                subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=str(repo), check=True)
                chk = subprocess.run(
                    ["git", "apply", "--check", str(patch_path)],
                    cwd=str(repo),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertEqual(chk.returncode, 0, f"git apply --check failed for {pkg_name}:\n{chk.stderr}")

    def test_03_lean_targets_no_forbidden_axioms_or_native_decide(self) -> None:
        checked_targets = [
            TASKS_DIR / "01-wst-kalmar-primegrid/labs/wst-hodge-lab/lean/drafts/HodgeKalmarPrimeGridTarget.lean",
            TASKS_DIR / "02-wst-hodge-rankdata/labs/wst-hodge-lab/lean/HodgeRankData.lean",
            TASKS_DIR / "04a-wst-spanning-assembly/labs/wst-hodge-lab/lean/HodgeSpanningDescentAssembly.lean",
        ]
        for target in checked_targets:
            raw = target.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF in {target}")
            txt = re.sub(r"/-.*?-/", "", raw.decode("utf-8"), flags=re.S)
            txt = re.sub(r"--[^\n]*", "", txt)
            for tok in ("sorry", "admit", "native_decide", "sorryAx", "ofReduceBool"):
                self.assertIsNone(
                    re.search(rf"\b{tok}\b", txt),
                    f"Forbidden token {tok!r} in {target.name}",
                )

        # Task 05: zero native_decide/ofReduceBool anywhere and 154/154 tame ledger intact
        sk = (TASKS_DIR / "05-wst-cb1-tame/labs/wst-hodge-lab/lean/drafts/HodgeChowBettiSexticSkeleton.lean").read_text(encoding="utf-8")
        self.assertNotIn("native_decide", sk)
        self.assertNotIn("ofReduceBool", sk)
        ledger = json.loads(
            (TASKS_DIR / "05-wst-cb1-tame/labs/wst-hodge-lab/witnesses/tame-blocks-154-qualification.json").read_text(encoding="utf-8")
        )
        self.assertTrue(ledger["all_qualified"])
        self.assertEqual(ledger["total_blocks"], 154)
        self.assertEqual(ledger["qualified_blocks"], 154)
        self.assertEqual(ledger["prime2_blocks"], 122)
        self.assertEqual(ledger["prime3_blocks"], 32)
        self.assertEqual(ledger["sorryAx_count"], 0)
        self.assertEqual(ledger["native_decide_count"], 0)

    def test_04_r2_markdown_operatorname_hygiene(self) -> None:
        banned = "\\" + "operatorname{"
        for md in (TASKS_DIR / "04b-r2-l92-ci/papers/hodge-conjecture/leaf-92-cycle-samples/geometry").glob("*.md"):
            self.assertNotIn(banned, md.read_text(encoding="utf-8"), f"Disallowed macro in {md.name}")
        readme06 = (TASKS_DIR / "06-w8-k22-and-picard-fuchs/README.md").read_text(encoding="utf-8")
        self.assertNotIn(banned, readme06)


class TestVisualizerIntegrity(unittest.TestCase):
    """Verify docs/index.html, docs/visualizers/index.html, and exact_certificates.json."""

    def test_05_certificates_json_matches_live_exact_verifiers(self) -> None:
        sys.path.insert(0, str(TASKS_DIR / "06-w8-k22-and-picard-fuchs"))
        import verify_k22_curvature_window as k22  # noqa: E402
        import verify_picard_fuchs_finite_gate as pf  # noqa: E402

        cert_path = VIZ_DIR / "exact_certificates.json"
        self.assertTrue(cert_path.is_file(), "Missing docs/visualizers/exact_certificates.json")
        raw = cert_path.read_bytes()
        self.assertNotIn(b"\r\n", raw, "CRLF in exact_certificates.json")
        disk_bundle = json.loads(raw.decode("utf-8"))

        live_k22 = k22.build_full_certificate()
        live_pf = pf.build_picard_fuchs_certificate()
        live_mcp = pf.build_mcp_jsonl_records(live_pf)

        self.assertEqual(disk_bundle["k22_curvature_window"]["certificate_sha256"], live_k22["certificate_sha256"])
        self.assertEqual(disk_bundle["picard_fuchs_finite_gate"]["certificate_sha256"], live_pf["certificate_sha256"])
        self.assertEqual(disk_bundle["mcp_jsonrpc_payloads"], live_mcp)

        # Regression checks: shifted sharpness controls are NOT float-1e-12 traps, and ray carries exact p/q strings
        sc = disk_bundle["picard_fuchs_finite_gate"]["sharpness_controls"]
        self.assertFalse(sc["shifted_indicial_m2_rejected_insufficient"]["float_1e12_trap_would_accept"])
        self.assertFalse(sc["shifted_indicial_m3_catches_t3_solution"]["float_1e12_trap_would_accept"])
        self.assertEqual(sc["shifted_indicial_m3_catches_t3_solution"]["first_nonzero_series_order"], 3)
        ray0 = disk_bundle["k22_curvature_window"]["su44_ray_m1_to_m10"][0]
        self.assertEqual(ray0["r80_min_slope"], "1/80")
        self.assertEqual(ray0["r16_min_slope"], "1/16")
        self.assertEqual(ray0["r16_centered_ch3_theta_at_b0"], "1/32")

        no_sha = {k: v for k, v in disk_bundle.items() if k != "bundle_sha256"}
        recomputed = hashlib.sha256(
            json.dumps(no_sha, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(disk_bundle["bundle_sha256"], recomputed)

    def test_06_html_zero_cdn_embedded_json_and_js_syntax(self) -> None:
        viz_path = VIZ_DIR / "index.html"
        idx_path = DOCS_DIR / "index.html"
        cert_bundle = json.loads((VIZ_DIR / "exact_certificates.json").read_text(encoding="utf-8"))

        for html_path in (viz_path, idx_path):
            self.assertTrue(html_path.is_file(), f"Missing {html_path}")
            raw = html_path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF in {html_path.name}")
            txt = raw.decode("utf-8")
            self.assertIn("<!DOCTYPE html>", txt)
            self.assertIn("</html>", txt)
            self.assertIsNone(re.search(r"<script[^>]+src=", txt, re.I), f"External script in {html_path.name}")
            self.assertIsNone(
                re.search(r'<link[^>]+href=["\']https?://', txt, re.I),
                f"External CDN link in {html_path.name}",
            )

        viz_txt = viz_path.read_text(encoding="utf-8")
        for tab_id in ("tab-artin", "tab-k22", "tab-pf"):
            self.assertIn(f'id="{tab_id}"', viz_txt)
        for marker in ("agLog10MPlus1", "evalExactCone", "zeroSeriesFail"):
            self.assertIn(marker, viz_txt, f"Missing expected visualizer helper {marker}")

        m_json = re.search(
            r'<script id="exact-certificates-data" type="application/json">\s*(.*?)\s*</script>',
            viz_txt,
            re.S,
        )
        self.assertIsNotNone(m_json, "Embedded exact-certificates-data JSON missing")
        assert m_json is not None
        embedded = json.loads(m_json.group(1))
        self.assertEqual(embedded["bundle_sha256"], cert_bundle["bundle_sha256"])

        scripts = re.findall(r"<script>\s*(.*?)\s*</script>", viz_txt, re.S)
        self.assertEqual(len(scripts), 1, f"Expected 1 inline JS block, got {len(scripts)}")

        node_exe = shutil.which("node")
        if node_exe is not None:
            with tempfile.TemporaryDirectory(prefix="viz-js-check-") as tmp:
                js_file = pathlib.Path(tmp) / "viz.js"
                js_file.write_text(scripts[0], encoding="utf-8", newline="\n")
                res = subprocess.run(
                    [node_exe, "--check", str(js_file)],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertEqual(res.returncode, 0, f"node --check failed:\n{res.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
