# Hodge for Programmers

> **Status Invariant:** The general Rational Hodge Conjecture (a Clay Millennium Prize Problem) remains **OPEN**. None of the repositories audited here (`theblobinc/Witness-State-Theory`, `PhantasticUniverse/formal-research`, or `lefttosolve2/open-math-agents`) proves the general Hodge Conjecture or an unconditional geometric Fermat sextic theorem in Lean 4.

## What This Repository Is (Plain English for Software Engineers)

If you are a programmer looking at recent automated theorem-proving and computational math repositories around the **Hodge Conjecture**, it is hard to tell what is actually verified by a proof kernel, what is conditional glue over unproved math assumptions, what is an exact integer/rational Python script, and what is floating-point numerical approximation.

This repository packages:

1. **A programmer-first architectural audit and mental model** ([`docs/hodge-for-programmers-right-now.md`](docs/hodge-for-programmers-right-now.md)) translating the live state across three active public repositories:
   - **`R1`** — `theblobinc/Witness-State-Theory` (`labs/wst-hodge-lab`, targeting Lean `4.35.0` + Mathlib `56a00585`),
   - **`R2`** — `PhantasticUniverse/formal-research` (`papers/hodge-conjecture`, targeting Lean `4.33.1` + Mathlib `0df444a3` and exact-`ℚ`/`ℚ(i)` Python verifiers, synced through `77d5486a` and `b554509e`),
   - **`OMA`** — `lefttosolve2/open-math-agents` (`wp-hodge-conjecture.*` reduction/proof DAG on Lean `4.33.1`).
2. **All 9 completed, end-to-end verified engineering packages** (`tasks/01-*` through `tasks/08-*`, with Task 4 split cleanly into its `R1` and `R2` halves) plus a **zero-CDN 5-tab interactive HTML5 visualizer** ([Live GitHub Pages Visualizer](https://roycekb0.github.io/hodge-for-programmers/visualizers/)). Every package includes:
   - Pristine upstream reference files (`upstream_orig/` where applicable) pinned by exact byte size, SHA-256, and Git blob SHA-1,
   - The verified Lean 4 / Python / CI implementation,
   - Clean, LF-normalized Git patches (`*.patch` on upstream patch packages) ready for `git apply`,
   - Automated unit and hypothesis-sharpness tests (`tests/`), including `leanchecker -v` kernel replay,
   - A SHA-bound `VERIFICATION_RECEIPT.json` recording exact compiler versions, axiom audits, and test runs.

---

## Repository Layout & Completed Task Packages

```text
hodge-for-programmers/
├── README.md
├── .gitattributes
├── .gitignore
├── .github/workflows/verify-all.yml              # Root CI (ubuntu-latest + windows-latest, Python 3.12)
├── docs/
│   ├── index.html                                # GitHub Pages landing index (Tasks 01..08 + 5-tab launcher)
│   ├── hodge-for-programmers-right-now.md        # Full cross-repo technical briefing & glossary
│   └── visualizers/
│       ├── index.html                            # Zero-CDN 5-tab interactive exact-Q/Q(i)/Z dashboard
│       └── exact_certificates.json               # Deterministic exact witness bundle uniting Tasks 06, 07, and 08
├── tests/
│   └── test_repo_hygiene_and_visualizer.py       # Cross-repo receipt (01..08), patch-apply, hygiene, & 5-tab visualizer suite
└── tasks/
    ├── 01-wst-kalmar-primegrid/                  # Task 1 (R1, Lean 4.35.0)
    ├── 02-wst-hodge-rankdata/                    # Task 2 (R1, Core Lean 4.35.0 & 4.33.1, zero axioms)
    ├── 03-w8-exact-qi/                           # Task 3 + Full W8 Port (R2, MERGED upstream @ b3cf79d)
    ├── 04a-wst-spanning-assembly/                # Task 4 — R1 Half (Lean 4.35.0)
    ├── 04b-r2-l92-ci/                            # Task 4 — R2 Half (R2, MERGED upstream @ 58991b4)
    ├── 05-wst-cb1-tame/                          # Task 5 (R1, Lean 4.35.0 + 154/154 Tame DFT Blocks)
    ├── 06-w8-k22-and-picard-fuchs/               # Task 6 (R2@b554509e/77d5486a K_{2,2} + Polar-Trace Wall + Picard-Fuchs Gate)
    ├── 07-prime-fourier-galois-projector/        # Task 7 (Lean 4.33.1/4.35.0 PrimeFourierProjector + OMAStreamPrefixReduction + Shioda Q/Φ_n)
    └── 08-gorenstein-liaison-delta-d-descent/    # Task 8 (Lean 4.33.1/4.35.0 GorensteinDeltaDDescent + GL_2(Z) LLL + d∈{4,6,33,50,114})
```

### Live 5-Tab Interactive Visualizers (GitHub Pages)

- **5-Tab Dashboard:** [`https://roycekb0.github.io/hodge-for-programmers/visualizers/`](https://roycekb0.github.io/hodge-for-programmers/visualizers/)
- **Landing Page:** [`https://roycekb0.github.io/hodge-for-programmers/`](https://roycekb0.github.io/hodge-for-programmers/)
- Five zero-CDN interactive tabs backed verbatim by exact `ℚ` / `ℚ(i)` / `ℤ` certificates (`docs/visualizers/exact_certificates.json`):
  1. **Artin–Greenberg Quantifier Race** (`#tab-artin`) — `m(n)` vs `n > exp(C (m + 1)^d)` algebraization lock-in vs super-critical degree escape.
  2. **Split Weil `K_{2,2}` Slope Polytope & `77d5486a` / `b554509e` Polar-Trace Wall** (`#tab-k22`) — Hermitian–Einstein cone `a^2 >= r|W|`, `K_{2,2}` Atiyah cuts `sum p_e q_e >= 8d`, `77d5486a` 16D polar-trace collapse (`EIGHT.md` 8/16 + `CROSSED.md` 8/16 + 3rd `(3,4;-4,3)/5` disk rank-16 Hessian wall, kernels `224->216+8` & `448->420+28`, protected 8-corner failure), and `R2@b554509e` 12D first-trace survival (`224->214+10`, `448->403+45`), `ch_4` `(z, w)` bilinear rank-`12/16` kill (`P_{a,j}Q_{i,b}+Q_{a,j}P_{i,b}`), `10-8` uncompensated `2,304`-pair positive control (`18432 + 256 T_tau`, `96 -> rk 39`, `36x64=2,304` pairs, `exp(T)` residual `{6:4, 8:4}` `|c|^2 = 2560^2`, `J_1` rank-`4/4` cut), `4096` sign-filter (`0` compensated), and `50/50` upstream mutation suite.
  3. **Picard–Fuchs Multiplicity Gate, Float Traps & MCP** (`#tab-pf`) — exact-`ℚ` recurrence inspector vs `10^-14`/`10^-15` float-gradient traps, rejected vacuous `te_res is None` empty-test-set flags (`vacuous_flag_traps`), and 1-click copyable JSON-RPC 2.0 `glove_symbolic_gradient` MCP payloads.
  4. **Prime-Factor Fourier Damped Flow vs `ω(m)`-Step Spectral Sweep & Shioda Symmetry** (`#tab-fourier`) — interactive `m ∈ {6, 30, 33, 114}` & exact rational `η` step-size comparison against sharp `ω(m)`-step exact `0/1` collapse, Shioda odd-prime cyclotomic table (`p = 3..43`, 133/133 odd characters inverted), and `m = 33` conductor-shell rank restoration (`9 < 10 -> 10/10`).
  5. **Degree-`d` Non-CI Gorenstein `Δ_d` + `GL_2(ℤ)` LLL Lexicographic Descent** (`#tab-gorenstein`) — interactive `d ∈ {4, 6, 33, 50, 114}` 2D `(deg, Δ_d)` horizontal CI trapping vs vertical non-CI Gorenstein drops, strict `Φ(Δ_d, deg)` descent chart, exact `GL_2(ℤ)` unimodular LLL (`det U = ±1`, `U^T G U = G_red`), and `B_d(r, Π_d z_0) != 0` residual detection.

### Upstream Integration & Live Sync (`PhantasticUniverse/formal-research`)

- **`03-w8-exact-qi` — MERGED UPSTREAM** in [`PhantasticUniverse/formal-research@b3cf79d`](https://github.com/PhantasticUniverse/formal-research/commit/b3cf79d) (*"Integrate RoyceKB0's exact Gaussian rational W8 verifiers"*), now used directly by `R2`'s `bundles/` track (`CONNECTED.md`, `CURVATURE.md`, `SCALED.md`, `EIGHT.md`, `STRICT.md`, `AXES.md`, `CROSSED.md`, `COUPLING.md`, `PAIR_CENSUS.md`, `OVERLAP.md`, `SWAP_ARROWS.md`).
- **`04b-r2-l92-ci` — MERGED UPSTREAM** in [`PhantasticUniverse/formal-research@58991b4`](https://github.com/PhantasticUniverse/formal-research/commit/58991b4) (*"Integrate RoyceKB0's pinned Leaf 92 Lake build and CI replay"*).
- **Live Upstream Sync (`77d5486a` & `b554509e`):** Task `06` is fully synchronized with [`formal-research@77d5486a`](https://github.com/PhantasticUniverse/formal-research/commit/77d5486afe586c2e8ae2c6b0e7e0e16774521920) (8+8 polar-trace Hessian wall & protected 8-corner obstruction) and [`formal-research@b554509e`](https://github.com/PhantasticUniverse/formal-research/commit/b554509e30044ee76fdab162888d9cd6ec394e08) (`OVERLAP` 12-dir kernel & `SWAP_ARROWS` 4096 sign-filter).

### Summary of Each Verified Package

| Package | Target Repo | Language / Toolchain | What Was Built & Verified |
| :--- | :--- | :--- | :--- |
| **[`tasks/01-wst-kalmar-primegrid`](tasks/01-wst-kalmar-primegrid)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` | Proved the open Kalmár prime-grid theorem `signedEvalPrimeGridTarget` (and `eval_neg_one_prime_pow`, `eval_neg_one_prime_grid`, `signedEvalPrimeGridTarget_ne`) in `HodgeKalmarPrimeGridTarget.lean` with `0` `sorryAx`, standard axioms only, and full `leanchecker -v` replay across all 5 Kalmár modules (`6/6` tests pass). |
| **[`tasks/02-wst-hodge-rankdata`](tasks/02-wst-hodge-rankdata)** | `R1` (`Witness-State-Theory`) | Core Lean `4.35.0` & `4.33.1` (`Init` only) + Python | Removed `import Lean` and purged all `by native_decide` (`Lean.ofReduceBool`) from `HodgeRankData.lean` and `tools/run_geometry.py` via 14 definitional `rfl` chunks. All 3 theorems (`blocksNonzero`, `blockRankTotal = 1751`, `blockCount = 876`) depend on **zero axioms (`[]`)** (`10/10` tests pass). |
| **[`tasks/03-w8-exact-qi`](tasks/03-w8-exact-qi)** | `R2` (`formal-research`, **MERGED @ `b3cf79d`**) | Pure Python `3.12+` stdlib (zero `numpy`) | Ported all 3 `split-weil-eightfold-smoothing` (`W8`) scripts from floating-point `numpy.linalg.svd`/`lstsq` to exact sparse Gaussian elimination over `ℚ(i)`, universal 16-basis checks, symbolic `ℤ[i][a,b]` GCD-48 proof, and symbolic Cayley–Hamilton identities running in **`< 2s`** (`18/18` tests pass). |
| **[`tasks/04a-wst-spanning-assembly`](tasks/04a-wst-spanning-assembly)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` | Wired `HodgeSpanning`, `HodgeDescent`, and `HodgeSpanningClosure` (`blockDet_product = 74 mod 109`) directly into `HodgeSpanningDescentAssembly.lean`, discharging `residue_finrank`, `period_finrank`, mod-`109` determinant nonvanishing, `residue_independent`, and `quot_prime_support` as proved theorems with `leanchecker -v` replay (`6/6` tests pass). |
| **[`tasks/04b-r2-l92-ci`](tasks/04b-r2-l92-ci)** | `R2` (`formal-research`, **MERGED @ `58991b4`**) | Lean `4.33.1` + Lake + GitHub Actions YAML | Pinned Leaf 92 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), added `lean-hodge-leaf-92-cycle-samples` CI job with `leanchecker -v` and `#print axioms` audit, and enforced Markdown `\mathrm{...}` hygiene (`6/6` tests pass). |
| **[`tasks/05-wst-cb1-tame`](tasks/05-wst-cb1-tame)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` + Python | Instantiated `NamedCycleCarrier := Fin 2293 →₀ ℤ` in `HodgeChowBettiSexticSkeleton.lean` (`0` `sorryAx` across 18 theorems), hardened `qualify_tame_blocks.py`, and kernel-qualified + `leanchecker -v`-verified **all `154/154` tame DFT blocks** (`122` at `p=2`, `32` at `p=3`) (`6/6` tests pass). |
| **[`tasks/06-w8-k22-and-picard-fuchs`](tasks/06-w8-k22-and-picard-fuchs)** | `R2` (`formal-research@b554509e`) + Standalone | Pure Python `3.12+` stdlib (zero `numpy`, zero floats) | Exact `ℚ` / `ℚ(i)` verifiers for `K_{2,2}` curvature/rank window (`136` quad + `880` cubic identities, `r=80` 0 completions, `K_{2,2}` cuts `>= 8d`, `77d5486a` 16D polar-trace collapse across 3 complementary disks + protected 8-corner failure + `64`-pair `PAIR_CENSUS`, `STRICT`/`AXES` `r=16`/`r=283`, and `b554509e` `OVERLAP` 12-dir kernel + `ch_4` `(z,w)` bilinear rank-`12/16` kill + `SWAP_ARROWS` `10-8` `2,304`-pair positive control + `4096` sign-filter + `50/50` upstream mutations) plus exact-`ℚ` Picard–Fuchs multiplicity gate, `vacuous_flag_traps` (`te_res is None` rejection), `10^-15`/`10^-14` traps, and JSON-RPC 2.0 MCP exporter (`19/19` tests pass). |
| **[`tasks/07-prime-fourier-galois-projector`](tasks/07-prime-fourier-galois-projector)** | `R2` + `OMA` | Lean `4.33.1` & `4.35.0` + Pure Python `3.12+` stdlib | Formalized `PrimeFourierProjector.lean` (universal `commuting_idempotent_spectral_sweep`, `ω(m)`-step exact sweep, concrete `m=6` witness on `ℚ^8`, 41/41 clean axioms on both Lean 4.33.1 & 4.35.0 + `leanchecker -v`), compiled & replayed `OMAStreamPrefixReduction.lean` against 21 upstream deps with honest scope audit, and built exact-`ℚ`/cyclotomic verifiers (`hodge_prime_fourier_residual.py` for `m ∈ {6,30,33,114}`, `verify_shioda_prime_symmetry.py` inverting 133/133 odd Dirichlet characters across `p=3..43` + composite `m=33` conductor-shell rank `9->10`) (`11/11` tests pass). |
| **[`tasks/08-gorenstein-liaison-delta-d-descent`](tasks/08-gorenstein-liaison-delta-d-descent)** | `R2` + Standalone | Lean `4.33.1` & `4.35.0` + Pure Python `3.12+` stdlib | Formalized `GorensteinDeltaDDescent.lean` (degree-`d` surface Chern/discriminant ladder, Gorenstein shift law, CI level-set trapping, non-CI strict `Δ_d` descent, 2D lexicographic `Φ` termination, `GL_2(ℤ)` unimodular Gram invariance & Hermite bound, concrete 7-step certs for `d ∈ {4,6,33,50,114}`, 29/29 clean axioms on Lean 4.33.1 & 4.35.0 + `leanchecker -v`) coupled with exact-`ℚ`/`ℤ` `hodge_orbit_delta_d_lll_descent.py` (`GL_2(ℤ)` LLL + 2D descent + `Π_d = E_d P_K` Galois-orbit `B_d(r, Π_d z_0) != 0` detection) (`13/13` tests pass). |

---

## How to Run the Verification Suites

### 1. Pure-Python Exact Arithmetic, Hygiene & 5-Tab Visualizer Tests (No Lean Required)

Packages `03`, `06`, `07` (non-Lean), `08` (non-Lean), and the root hygiene/visualizer suite require **only Python 3.12+ standard library** (`0` third-party packages):

```bash
python -B -m unittest discover -s tasks/03-w8-exact-qi/tests -p "test_*.py" -v
python -B -m unittest discover -s tasks/06-w8-k22-and-picard-fuchs/tests -p "test_*.py" -v
python -B -m unittest discover -s tasks/07-prime-fourier-galois-projector/tests -p "test_*.py" -v
python -B -m unittest discover -s tasks/08-gorenstein-liaison-delta-d-descent/tests -p "test_*.py" -v
python -B -m unittest discover -s tests -p "test_*.py" -v
```

### 2. Full Lean 4 + `leanchecker` Test Suites

Each Lean task's `unittest` suite checks upstream blob digests, token/axiom hygiene, independent Python arithmetic oracles, clean `git apply` (on patch packages), full `lean` compilation, and `leanchecker -v` kernel replay. Configure environment variables if your toolchains live outside the default paths:

- **Lean `4.35.0` + Mathlib `56a00585` packages (`01`, `02`, `04a`, `05`):**
  - `LEAN_EXE` — path to Lean `4.35.0` `lean` binary
  - `LEANCHECKER_EXE` — path to Lean `4.35.0` `leanchecker` binary
  - `MATHLIB_PROJECT` — path to built Mathlib `56a00585` Lake workspace

```bash
cd tasks/01-wst-kalmar-primegrid   && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/02-wst-hodge-rankdata     && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/04a-wst-spanning-assembly && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/05-wst-cb1-tame           && python -B -m unittest discover -s tests -p "test_*.py" -v
```

- **Lean `4.33.1` + Mathlib `0df444a3` (and `4.35.0`) packages (`04b`, `07`, `08`):**
  - `LEAN_4331_EXE` / `LEAN_EXE`, `LEANCHECKER_4331_EXE` / `LEANCHECKER_EXE`, `LAKE_4331_EXE`, `L92_STAGE_DIR`, `REQUIRE_LEAN=1`

```bash
cd tasks/04b-r2-l92-ci && python -B -m unittest discover -s tests -p "test_*.py" -v
REQUIRE_LEAN=1 python -B -m unittest discover -s tasks/07-prime-fourier-galois-projector/tests -p "test_*.py" -v
REQUIRE_LEAN=1 python -B -m unittest discover -s tasks/08-gorenstein-liaison-delta-d-descent/tests -p "test_*.py" -v
```

---

## How to Apply the `.patch` Files to Upstream Checkouts

Every `.patch` file uses LF line endings and paths relative to the upstream repository root:

- **Against `theblobinc/Witness-State-Theory`:**
  ```bash
  git apply --check /path/to/hodge-for-programmers/tasks/01-wst-kalmar-primegrid/wst-kalmar-primegrid.patch
  git apply --check /path/to/hodge-for-programmers/tasks/02-wst-hodge-rankdata/wst-hodge-rankdata.patch
  git apply --check /path/to/hodge-for-programmers/tasks/04a-wst-spanning-assembly/wst-spanning-assembly.patch
  git apply --check /path/to/hodge-for-programmers/tasks/05-wst-cb1-tame/wst-cb1-tame.patch
  ```

- **Against `PhantasticUniverse/formal-research` (`@ 6f3578b1eebb5bf9484e6d9d0bed19cc2e2e8fbb`):**
  ```bash
  git apply --check /path/to/hodge-for-programmers/tasks/03-w8-exact-qi/w8-exact-qi.patch
  git apply --check /path/to/hodge-for-programmers/tasks/04b-r2-l92-ci/r2-l92-ci.patch
  ```
