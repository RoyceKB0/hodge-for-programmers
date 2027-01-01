# Hodge for Programmers

> **Status Invariant:** The general Rational Hodge Conjecture (a Clay Millennium Prize Problem) remains **OPEN**. None of the repositories audited here (`theblobinc/Witness-State-Theory`, `PhantasticUniverse/formal-research`, or `lefttosolve2/open-math-agents`) proves the general Hodge Conjecture or an unconditional geometric Fermat sextic theorem in Lean 4.

## What This Repository Is (Plain English for Software Engineers)

If you are a programmer looking at recent automated theorem-proving and computational math repositories around the **Hodge Conjecture**, it is hard to tell what is actually verified by a proof kernel, what is conditional glue over unproved math assumptions, what is an exact integer/rational Python script, and what is floating-point numerical approximation.

This repository packages:

1. **A programmer-first architectural audit and mental model** ([`docs/hodge-for-programmers-right-now.md`](docs/hodge-for-programmers-right-now.md)) translating the live state across three active public repositories:
   - **`R1`** — `theblobinc/Witness-State-Theory` (`labs/wst-hodge-lab`, targeting Lean `4.35.0` + Mathlib `56a00585`),
   - **`R2`** — `PhantasticUniverse/formal-research` (`papers/hodge-conjecture`, targeting Lean `4.33.1` + Mathlib `0df444a3` and Python verifiers),
   - **`OMA`** — `lefttosolve2/open-math-agents` (`wp-hodge-conjecture.*` reduction/proof DAG on Lean `4.33.1`).
2. **All 7 completed, end-to-end verified engineering packages** (`tasks/01-*` through `tasks/06-*`, with Task 4 split cleanly into its `R1` and `R2` halves) plus a **zero-CDN interactive HTML5 visualizer** ([Live GitHub Pages Visualizer](https://roycekb0.github.io/hodge-for-programmers/visualizers/)). Every package includes:
   - Pristine upstream reference files (`upstream_orig/`) pinned by exact byte size, SHA-256, and Git blob SHA-1,
   - The verified Lean 4 / Python / CI implementation,
   - A clean, LF-normalized Git patch (`*.patch`) ready for `git apply`,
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
│   ├── index.html                                # GitHub Pages landing index
│   ├── hodge-for-programmers-right-now.md        # Full cross-repo technical briefing & glossary
│   └── visualizers/
│       ├── index.html                            # Zero-CDN interactive Artin-Greenberg / K2,2 / Picard-Fuchs dashboard
│       └── exact_certificates.json               # Deterministic exact-Q / Q(i) witness bundle from Task 06
├── tests/
│   └── test_repo_hygiene_and_visualizer.py       # Cross-repo receipt, patch-apply, hygiene, & visualizer integrity suite
└── tasks/
    ├── 01-wst-kalmar-primegrid/                  # Menu Task 1 (R1, Lean 4.35.0)
    ├── 02-wst-hodge-rankdata/                    # Menu Task 2 (R1, Core Lean 4.35.0 & 4.33.1)
    ├── 03-w8-exact-qi/                           # Menu Task 3 + Full W8 Port (R2, MERGED upstream @ b3cf79d)
    ├── 04a-wst-spanning-assembly/                # Menu Task 4 — R1 Half (Lean 4.35.0)
    ├── 04b-r2-l92-ci/                            # Menu Task 4 — R2 Half (R2, MERGED upstream @ 58991b4)
    ├── 05-wst-cb1-tame/                          # Menu Task 5 (R1, Lean 4.35.0 + 154/154 Tame DFT Blocks)
    └── 06-w8-k22-and-picard-fuchs/               # Task 6 — Split Weil K_{2,2} Curvature/Rank Window & Picard-Fuchs Gate (Pure Python 3.12+)
```

### Live Interactive Visualizers (GitHub Pages)

- **Dashboard:** [`https://roycekb0.github.io/hodge-for-programmers/visualizers/`](https://roycekb0.github.io/hodge-for-programmers/visualizers/)
- **Landing Page:** [`https://roycekb0.github.io/hodge-for-programmers/`](https://roycekb0.github.io/hodge-for-programmers/)
- Three zero-CDN interactive tabs backed directly by exact `ℚ` / `ℚ(i)` certificates (`docs/visualizers/exact_certificates.json`):
  1. **Artin–Greenberg Quantifier Race** (`m(n)` vs `n > exp(C (m + 1)^d)` lock-in vs degree escape),
  2. **Split Weil `K_{2,2}` Curvature-vs-Rank Polytope** (`a^2 >= r|W|`, `ab + cd = 0`, `sum p_e q_e >= 8d`, `8/16` moving directions),
  3. **Picard–Fuchs Finite-to-Infinite Gate** (exact-`ℚ` recurrence inspector vs `10^-14`/`10^-15` float-gradient traps + 1-click copyable JSON-RPC 2.0 MCP payloads).

### Upstream Integration Status (`PhantasticUniverse/formal-research`)

- **`03-w8-exact-qi` — MERGED UPSTREAM** in [`PhantasticUniverse/formal-research@b3cf79d`](https://github.com/PhantasticUniverse/formal-research/commit/b3cf79d) (*"Integrate RoyceKB0's exact Gaussian rational W8 verifiers"*), now used directly by `R2`'s new `bundles/` track (`CONNECTED.md`, `CURVATURE.md`, `SCALED.md`, `EIGHT.md`, `MATCHING.md`).
- **`04b-r2-l92-ci` — MERGED UPSTREAM** in [`PhantasticUniverse/formal-research@58991b4`](https://github.com/PhantasticUniverse/formal-research/commit/58991b4) (*"Integrate RoyceKB0's pinned Leaf 92 Lake build and CI replay"*).

### Summary of Each Verified Package

| Package | Target Repo | Language / Toolchain | What Was Built & Verified |
| :--- | :--- | :--- | :--- |
| **[`tasks/01-wst-kalmar-primegrid`](tasks/01-wst-kalmar-primegrid)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` | Proved the open Kalmár prime-grid theorem `signedEvalPrimeGridTarget` (and `eval_neg_one_prime_pow`, `eval_neg_one_prime_grid`, `signedEvalPrimeGridTarget_ne`) in `HodgeKalmarPrimeGridTarget.lean` with `0` `sorryAx`, standard axioms only, and full `leanchecker -v` replay across all 5 Kalmár modules (`6/6` Python tests pass). |
| **[`tasks/02-wst-hodge-rankdata`](tasks/02-wst-hodge-rankdata)** | `R1` (`Witness-State-Theory`) | Core Lean `4.35.0` & `4.33.1` (`Init` only) + Python | Removed `import Lean` and purged all `by native_decide` (`Lean.ofReduceBool`) from `HodgeRankData.lean` and its generator `tools/run_geometry.py` by partitioning the 876 Fermat sextic projector blocks into 14 definitional `rfl` chunks. All 3 theorems (`blocksNonzero`, `blockRankTotal = 1751`, `blockCount = 876`) now depend on **zero axioms (`[]`)** (`10/10` Python tests pass). |
| **[`tasks/03-w8-exact-qi`](tasks/03-w8-exact-qi)** | `R2` (`formal-research`) | Pure Python `3.12+` stdlib (zero `numpy`) | Ported all 3 `split-weil-eightfold-smoothing` (`W8`) scripts (`verify_eightfold_lci.py`, `verify_order2_and_spin.py`, `verify_higher_dim_obstructions.py`) from floating-point `numpy.linalg.svd`/`lstsq` (`>200` CPU-min hangs, single random seeds, finite `51×51` box checks) to exact sparse Gaussian elimination over `ℚ(i)`, universal 16-basis `M_4(ℂ)` first- and second-order checks, symbolic `ℤ[i][a,b]` all-`ℤ²` GCD-48 proof, and symbolic Cayley–Hamilton identities running in **`< 2s`**, plus `R2` CI Markdown `\mathrm{...}` hygiene (`18/18` Python tests pass). |
| **[`tasks/04a-wst-spanning-assembly`](tasks/04a-wst-spanning-assembly)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` | Wired `HodgeSpanning` (`spanningRankTotal = 1751`, `blockDet2_ne_zero`, `blockDet1_ne_zero`), `HodgeDescent` (`lexSmallerCount = 875`, `fixedCount = 1`, `galoisOrbitCount = 876`), and `HodgeSpanningClosure` (`blockDet_product = 74 mod 109`, `saturationDisc`, `discRatio`) directly into `HodgeSpanningDescentAssembly.lean`, discharging `residue_finrank`, `period_finrank`, mod-`109` determinant nonvanishing, `residue_independent`, and `quot_prime_support` as proved theorems rather than assumed struct fields, with an explicit non-vacuity model witness and `leanchecker -v` replay (`6/6` Python tests pass). |
| **[`tasks/04b-r2-l92-ci`](tasks/04b-r2-l92-ci)** | `R2` (`formal-research`) | Lean `4.33.1` + Lake + GitHub Actions YAML | Added `lean-toolchain` (`v4.33.1`), `lakefile.toml`, and `lake-manifest.json` (`mathlib` `0df444a3`) to `papers/hodge-conjecture/leaf-92-cycle-samples/`, added the `lean-hodge-leaf-92-cycle-samples` CI job to `.github/workflows/verify.yml` (building all 11 Leaf 92 modules, running `leanchecker -v`, auditing all 10 `LeafBridge` `#print axioms` reports, and checking finite geometry controls), purged CI-failing `\operatorname` macros from `leaf-92-cycle-samples/geometry/*.md`, and corrected `papers/hodge-conjecture/README.md` (`19` merged `OMA` PRs + `#408771` `OPEN`/pre-empted by `#406692`) (`6/6` Python tests pass). |
| **[`tasks/05-wst-cb1-tame`](tasks/05-wst-cb1-tame)** | `R1` (`Witness-State-Theory`) | Lean `4.35.0` + Mathlib `56a00585` + Python | Instantiated the concrete `CB1-finite` named-family cycle carrier `NamedCycleCarrier := Fin 2293 →₀ ℤ` in `HodgeChowBettiSexticSkeleton.lean` (`0` `sorryAx` across all 18 proved descent, closure, 4-stratum partition/exhaustiveness, and `CB1-finite` carrier/bridge theorems; constructor-bound to `HodgeTameSourceDescriptorRegistry` in `HodgeCB1TameTest.lean`), hardened `src/qualify_tame_blocks.py` for manifest-less Git checkouts, LF/UTF-8 receipts, Win32 ASLR `.olean` resilience, and `Lean.ofReduceBool` rejection, and kernel-qualified + `leanchecker -v`-verified **all `154/154` tame DFT blocks** (`122` at `p=2`, `32` at `p=3`) into `tame-blocks-154-qualification.json` (`6/6` Python tests pass). |
| **[`tasks/06-w8-k22-and-picard-fuchs`](tasks/06-w8-k22-and-picard-fuchs)** | `R2` (`formal-research@b398720`) + Standalone | Pure Python `3.12+` stdlib (zero `numpy`, zero floats) | Exact `ℚ` / `ℚ(i)` verifiers for `R2`'s `CURVATURE.md`/`SCALED.md`/`CONNECTED.md`/`EIGHT.md` Split Weil `K_{2,2}` window (136 quadratic + 880 cubic Hermitian–Einstein identities, `r=80` unequal-rank scan `6,602` splits / `20,665` feasible / `0` completions, `r=16` borderline `b_0=4` cubic obstruction `ch_3·θ = 2 ≠ 0`, `K_{2,2}` cut bounds `sum p_e q_e >= 8d` for `d ∈ {1,2,4}`, `8/16` moving directions) plus an exact-`ℚ` Fuchsian Picard–Fuchs finite-to-infinite multiplicity zero-gate (Legendre, Kummer K3 Clausen & Clausen-square identity, Dwork K3, Fermat Sextic `X_6`, shifted-indicial sharpness, `10^-15`/`10^-14` rational traps, and JSON-RPC 2.0 MCP `glove_symbolic_gradient` exporter) (`16/16` Python tests pass in `< 2s`). |

---

## How to Run the Verification Suites

### 1. Pure-Python Exact Arithmetic, Hygiene & Visualizer Tests (No Lean Required)

Packages `03-w8-exact-qi`, `06-w8-k22-and-picard-fuchs`, and the root hygiene/visualizer suite require **only Python 3.12+ standard library** (`0` third-party packages):

```bash
python -B -m unittest discover -s tasks/03-w8-exact-qi/tests -p "test_*.py" -v
python -B -m unittest discover -s tasks/06-w8-k22-and-picard-fuchs/tests -p "test_*.py" -v
python -B -m unittest discover -s tests -p "test_*.py" -v
```

### 2. Full Lean 4 + `leanchecker` Test Suites

Each Lean task's `unittest` suite checks upstream blob digests, token/axiom hygiene, independent Python arithmetic oracles, clean `git apply` against pristine upstream sources, full `lean` compilation, and `leanchecker -v` kernel replay. Configure environment variables if your toolchains live outside the default paths:

- **Lean `4.35.0` + Mathlib `56a00585` packages (`01`, `02`, `04a`, `05`):**
  - `LEAN_EXE` — path to Lean `4.35.0` `lean` binary
  - `LEANCHECKER_EXE` — path to Lean `4.35.0` `leanchecker` binary
  - `MATHLIB_PROJECT` — path to built Mathlib `56a00585` Lake workspace

```bash
cd tasks/01-wst-kalmar-primegrid && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/02-wst-hodge-rankdata   && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/04a-wst-spanning-assembly && python -B -m unittest discover -s tests -p "test_*.py" -v
cd tasks/05-wst-cb1-tame         && python -B -m unittest discover -s tests -p "test_*.py" -v
```

- **Lean `4.33.1` + Mathlib `0df444a3` package (`04b`):**
  - `LEAN_4331_EXE` — path to Lean `4.33.1` `lean` binary
  - `LAKE_4331_EXE` — path to Lean `4.33.1` `lake` binary
  - `L92_STAGE_DIR` — path to a Lean `4.33.1` Lake staging checkout with Mathlib `v4.33.1` cache fetched

```bash
cd tasks/04b-r2-l92-ci && python -B -m unittest discover -s tests -p "test_*.py" -v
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
