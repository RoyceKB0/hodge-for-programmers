# Task 06 — Split Weil `K_{2,2}` Curvature/Rank Window & Picard–Fuchs Exact-`Q` Gate

Pure Python 3.12+ standard-library (`0` third-party packages, `0` floats, `0` NumPy, `0` tolerances) exact-`Q` / `Q(i)` verifiers for:

1. **`verify_k22_curvature_window.py`** — Exact verification of the Split Weil Eightfold (`E_i^8`) bundle curvature cone, `SU(4,4)` invariance hyperplane, `K_{2,2}` Atiyah cut tensor-rank bounds, and `8/16` moving-direction tangent ranks from `PhantasticUniverse/formal-research@b398720` (`CURVATURE.md`, `SCALED.md`, `CONNECTED.md`, `EIGHT.md`):
   - **Hermitian–Einstein curvature cone (`a^2 >= r |W|`):** Verifies all `136` polarized Hermitian quadratic exterior identities (`CURVATURE.md`) and all `4 x 220 = 880` polarized cubic equality-cone vanishings (`SCALED.md`) over `Q(i)`, confirming that all four `r = 80` squares `[36, 4, 1, 9]` fall strictly below `80` and that the `r = 16` borderline factor `b_0 = 4` (`b_0^2 = 16 = r`) hits exact equality with nonzero centered cubic integral `8 a^3 / r^2 = 2` (ruling out polystability).
   - **`SU(4,4)` invariance hyperplane (`a b + c d = 0`) & unequal-rank exhaustion:** Exhausts all positive first-moment splits (`6,602` splits, `20,665` rank-feasible ordered tuples) for `r t + s u = 12800`, `a t + c u = b r + d s = 320`, `a b + c d = 0`, `r, s, t, u >= 4`, `r <= a^2`, `s <= c^2`, proving `0` integral semistable completions exist at the `r = 80` normalization (while confirming the `r = 16` scaled window admits the borderline tuple `(16, 16, 16, 16; 4, 12, 24, -8)`).
   - **`K_{2,2}` Atiyah cut / tensor-rank bound (`sum p_e q_e >= 8 d`):** Evaluates the exact odd-by-odd period variation `M_i = (delta ch(C_i))_{odd|odd}` over `Q(i)` across `tau in {0, 1}` and period ranks `d in {1, 2, 4}` (all 8 rank-1 coordinate directions, coupled rank-2, dense rank-4), proving `sum_{i=0..3} M_i == 0`, single-corner rank `2 d`, adjacent-pair cut rank `4 d`, disjoint-cut lower bound `sum p_e q_e >= 8 d`, and exact edge-balance `F_{ij} = (M_i - M_j)/2 + (M_1 + M_3)/4`.
   - **`EIGHT.md` `8/16` moving directions:** Verifies level-5 Gaussian unit rigidity (`u = 1 mod 5 => u = 1`), the `K^0` operator `([2]^* - 64)([2]^* - 256) -> [11520, 0, 0]`, `chi(End G) = 512 m^4 - 2 D N^8` across the 135-point interpolation grid, slice differences `36864 m^2` and `-10752 m^2`, and exact `Q(i)` obstruction rank `8` on the 16-dimensional polarized Weil disk (`8/16` moving directions for quotient `G`, vs `4/16` rotation and `0/16` diagonal).
   - Emits deterministic exact-rational JSON (`--json-out`) for the interactive visualizer.

2. **`verify_picard_fuchs_finite_gate.py`** — Exact-`Q` holonomic / Fuchsian Picard–Fuchs differential operator verifier, finite-to-infinite multiplicity gate, and JSON-RPC 2.0 MCP exporter:
   - Represents arbitrary `L in Q[t][d/dt]` (and converts `theta = t d/dt` operators via exact Stirling numbers of the second kind), computes exact Fuchsian regularity and the indicial polynomial `I_L(rho) in Q[rho]`, and derives the exact Cauchy root bound & sharp multiplicity threshold `M_min(L)` above which `I_L(n) != 0` for all `n > M_min(L)` (so finite vanishing through `M >= M_min(L)` logically proves vanishing to all orders `n in N`).
   - Certifies four concrete geometric period recurrences with `0` float tolerance:
     - Legendre / Split-Weil Elliptic Period (`order 2`, `M = 24`, `c_n = C(2n,n)^2 / 16^n`),
     - Kummer K3 Clausen Period (`order 3`, `M = 24`, `c_n = C(2n,n)^3 / 64^n`) plus an all-orders proof of Clausen's square identity `y_K3(t) == ({}_2F_1(1/4, 1/4; 1; t))^2`,
     - Dwork Quartic K3 Pencil (`order 3`, `M = 20`, `c_n = (4n)! / (n!)^4`),
     - Fermat Sextic Fourfold `X_6` Dwork Pencil (`order 5`, `M = 16`, `c_n = (6n)! / (n!)^6`).
   - Includes a shifted-indicial sharpness control (`I_L(rho) = rho(rho - 3)`, `M_min = 3`, proving `M = 2` is rejected as insufficient while `M = 3` catches `t^3 + ...`) and exact `10^-15` / `10^-14` rational perturbation traps that a `10^-12` float tolerance would falsely accept while the exact-`Q` gate rejects them at the exact first nonzero order.
   - Exports valid JSON-RPC 2.0 `tools/call` payloads (`method: "tools/call"`, `params.name: "glove_symbolic_gradient"`) with exact-`Q` ground-truth witness keys (`--export-mcp-jsonl`).

## Quick Run

```bash
python -B verify_k22_curvature_window.py
python -B verify_picard_fuchs_finite_gate.py --export-mcp-jsonl mcp_picard_fuchs_payloads.jsonl
python -B -m unittest discover -s tests -p "test_*.py" -v
```
