# Split Weil Abelian Eightfold: Codimension-1 LCI Smoothing, Order-$t^2$ Bulk Cancellation & Higher-Dimensional Obstructions

Xavier Butler · 1 January 2027 · AI-assisted research notes

**Open problem.** The rational Hodge conjecture on a very general $\mathrm{SU}(4,4)$ split Weil abelian eightfold remains open. Nothing here claims an unconditional proof of the Hodge conjecture on abelian eightfolds. The scripts below verify finite linear-algebraic, PDE-jet, theta-ideal, and arithmetic identities exactly over $\mathbb{Q}(i)$, $\mathbb{Q}$, and polynomial rings $\mathbb{Z}[\dots]$; turning bulk order-$t^2$ cancellation into a global algebraic deformation requires resolving the codimension-$\ge 2$ multiple-crossing strata and higher-multiplicity ramified covers.

---

## Summary of Verified Results

### 1. Three-Tier Codimension-1 LCI Weil Cycle on $A_0 = E_i^8$ ([verify_eightfold_lci.py](verify_eightfold_lci.py))
On the split product $A_0 = E_i^8 = (E_i^4)^2$ with $\mathbb{Q}(i)$-action $J = \operatorname{diag}(i,i,i,i,-i,-i,-i,-i)$, consider the 262-component effective 4-cycle
$$W_8^{\mathrm{LCI}} = \underbrace{\sum_{\det M = 1} S_M}_{64\text{ diagonal graphs (wt }1\text{)}} + 4\underbrace{\sum H^{(2)}}_{192\text{ hybrid 4-tori (wt }4\text{)}} + 64\underbrace{\sum E_{p_1 p_2}}_{6\text{ coord 4-tori (wt }64\text{)}}.$$
- **Exact cohomology class:** In the 70-dimensional basis of $\Lambda^4(\mathbb{C}^8)$, $[W_8^{\mathrm{LCI}}] = 64 H + 64 R$ (where $H = \Theta^4/24$ and $R = \operatorname{Re}\Omega_W$), verified over $\mathbb{Z}[i]$ with exact residual `0` and Euler-difference invariant $\Delta(W_8^{\mathrm{LCI}}) = 64 \times 1152 = 73{,}728 \ne 0$.
- **Exact first-order LCI smoothing across all 16 $\mathrm{SU}(4,4)$ basis directions:** Across all 262 abelian 4-fold types, there are **3,264** codimension-1 (abelian-threefold) LCI intersections (`768` Tier 0–1, `2,112` Tier 1–1, `384` Tier 1–2) and **4,192** complex normal-bundle obstruction equations over $\mathbb{Q}(i)$.
  - At the **exact Weil weights `(1, 4, 64)`**, all 4,192 equations vanish identically over $\mathbb{Q}(i)$ across all 16 standard basis matrices $E_{p,q} \in M_4(\mathbb{Z}[i])$ (hence every $B \in M_4(\mathbb{C})$ by $\mathbb{C}$-linearity):
    - All 4 diagonal $E_{p,p}$: $\mathrm{ob}_1 = 0$ identically (`0` nonzero residues).
    - All 12 off-diagonal $E_{p,q}$: exact residual $= 0$ in $\mathbb{Q}(i)^{4192}$ (rank `2,592`), with unique Hermitian minimal-norm solution $\rho_{\min} \in \mathbb{Z}[i]^{3264}$ satisfying $|\rho|^2 = 1$ on `128` `(0,1)` edges and `256` `(1,1)` edges, and $|\rho|^2 = 16$ ($|\rho| = 4$) on `64` `(1,2)` edges.
    - Projective weight uniqueness: the joint 24-column Tier-1 $\oplus$ Tier-2 cokernel matrix across all 12 off-diagonal $E_{p,q}$ has full $\mathbb{Q}(i)$-rank `24`, locking $(w_0 : w_1 : w_2) = (1 : 4 : 64)$.
  - At **wrong weights `(1, 2, 16)`**, all 12 off-diagonal $E_{p,q}$ are obstructed (exact cokernel rank `12/12`; every non-diagonal $B \in M_4(\mathbb{C})$ fails).
  - Subtype ablation proves all `576` `11_same_pq` edges are redundant (`16/16` solvable with exact residual `0`), whereas both `11_same_p` and `11_same_q` are indispensable (cokernel rank `12/12` if dropped).

### 2. Universal Order-$t^2$ Bulk PDE Cancellation, Odd-Spin Double Cover & Universal GCD-48 Law ([verify_order2_and_spin.py](verify_order2_and_spin.py))
- **Exact nonlinear complexity PDE:** On the exact polarized Weil family $Z_t = z + t\,S(B)\,\bar z$ ($S(B) = \bigl(\begin{smallmatrix}0 & B \\ B^T & 0\end{smallmatrix}\bigr)$, exact for all $|t| < \|B\|^{-1}$), any smooth component $S_\alpha$ satisfies
  $$\text{Order }t^1:\quad \bar\partial W = -S_{nb}, \qquad \text{Order }t^2:\quad \bar\partial V = (\partial W)\,S_{bb} - S_{nn}\,\overline{\partial W}.$$
- **Universal bulk intersection-shift cancellation:** Using the exact doubly-periodic Weierstrass function $\tilde\zeta(w) = \zeta(w) - \pi\bar w$, the anti-meromorphic term $-S_{nn}\overline{\partial W}$ is absorbed identically by $Z_t$, and the holomorphic double-pole term $(\partial W)S_{bb}$ cancels identically (exact residual `0` in $\mathbb{Q}(i)$ and $\mathbb{Z}[B,\wp,t]/(t^4)$) on both Tier-0 $S_I$ and all `4,224` active Tier-1 $H^{(2)}$ pole incidences across all 16 $\mathrm{SU}(4,4)$ basis directions when each pole locus $\{f_k = 0\}$ is shifted to $\{f_k = t\,\delta_k^{\mathrm{reg}}\}$ (plus the modular deformation of $E_i$ along diagonal entries).
- **4D odd-spin ramified double cover & global $2\Theta/\wp'$ geometry:** On $E_i^4$, $|\ker(1-i)| = 2 < 4 = w_E$ forces multiplicity 2 on the two translates of $E_{02}$. Among all 16 square roots $\mathcal{L}_\chi^{\otimes 2} \cong \mathcal{O}(B_{02})$, the unique odd-spin characteristic $\chi_{\mathrm{spin}} = ((\tfrac12,\tfrac12),(\tfrac12,\tfrac12))$ admits a unique (`nulldim = 1` over $\mathbb{Q}(i)$) compatible pair $(h_1, h_3)$ factorizing in closed form via $e_A(z) = \theta_{11}(z)\theta_{11}(z-\frac{1+i}{2})$, $e_B(z) = \theta_{11}(z-\frac12)\theta_{11}(z-\frac{i}{2})$. Globally, all components of $W_{\min}^+$ lie in $\{Z_0 Z_1 = Z_2 Z_3\}$ and all 262 components of $W_8^{\mathrm{LCI}}$ lie in $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$ over $\mathbb{Q}(i)$; $H^0(\mathcal{O}(2\Theta))$ does not separate $\det M = \pm 1$, while $\prod \wp'(z_{4+j}) = \pm\prod \wp'(z_j)$ separates them cleanly.
- **Universal GCD-48 arithmetic identity:** For the slice-difference functional $\Delta_{a,b}(E) = (a^2+b^2)^4\chi(j_{1,0}^*E) - \chi(j_{a,b}^*E)$ on $A_0 = E_i^8$, we prove symbolically in $\mathbb{Z}[i][a,b]$ over all $(a,b) \in \mathbb{Z}^2$:
  $$\Delta_{a,b}(H) = 0, \qquad \Delta_{a,b}(R) = 32\,[ab(a^2-b^2)]^2 \equiv 0 \pmod{1152}, \qquad \Delta_{a,b}(I) = -8\,ab(a^2-b^2)(a^4-6a^2b^2+b^4) \equiv 0 \pmod{48},$$
  establishing `48` as the universal sharp GCD over all integer slices $(a,b)\in\mathbb{Z}^2$, uniquely minimized at $(2,1)$.

### 3. Higher-Dimensional Obstruction Walls & Non-Abelian $\mathrm{Sp}(2)$ Rank Threshold ([verify_higher_dim_obstructions.py](verify_higher_dim_obstructions.py))
- **Rank-0 semiregularity ceiling:** On fourfolds, any simple rank-0 object with $\operatorname{ch}_2(E) = \alpha$ satisfies $\operatorname{ext}^2(E,E) \ge \int_X \alpha^2 - 2$, overtaking $h^{1,3} + h^{2,4}$ (`21` on $X_4$, `22` on $A_4$, `42` on $K3\times K3$, `426` on $X_6$) quadratically under scaling $\alpha \mapsto m\alpha$.
- **AM–GM Cayley–Bacharach overdetermination:** Cutting codimension-2 cycles down to points gives $\text{eqs}/\text{DOF} \ge (n^n/n! - 1)/n$, which is `< 1` only for surfaces ($n=2$: `1/2 = 0.50`) and strictly overdetermined for $n \ge 3$ ($n=3$: `7/6 ≈ 1.17`; $n=4$: `29/12 ≈ 2.42`).
- **Non-abelian $\mathfrak{sp}(2)\otimes\mathfrak{su}(r)$ spinor-instanton threshold:** Proved symbolically in $\mathbb{Z}[M]/(\operatorname{Tr} M)$, every $2\times 2$ and $3\times 3$ traceless matrix satisfies $2\operatorname{Tr}(M^4) = (\operatorname{Tr} M^2)^2$ identically; because $\Lambda^{\mathrm{even}}(\mathbb{R}^8)$ is commutative, every $\mathfrak{su}(r_0)$ curvature ($r_0 \in \{2,3\}$) is locked to $\operatorname{ch}_4 = \frac{1}{12}\operatorname{ch}_2^2 \ge 0$ ($2R\operatorname{ch}_4/\operatorname{ch}_2^2 = R/6 \ge 1/3$ for $r_0=2$ and $\ge 1/2$ for $r_0=3$). Negative $\operatorname{ch}_4$ first opens at $r = 4$ via the tautological $\mathfrak{sp}(2) \hookrightarrow \mathfrak{su}(4)$ spinor instanton ($\operatorname{ch}_4/\operatorname{ch}_2^2 = -1/12$, normalized to $\operatorname{ch}_2^2 = 3/40 = +0.075$, $2r\operatorname{ch}_4 = -r/80$, $\chi = (6-r)/80$), hitting exact criticality $\chi = 0$ at $r = 6$ and strictly negative $\chi < 0$ at $r \ge 7$ ($-1/40 = -0.025$ at $r = 8$, with exact nonzero $\mathrm{SU}(2,2)$ Weil projection $\langle\operatorname{ch}_2, \operatorname{Re}\Omega_{\mathrm{Weil}}\rangle = 4 \ne 0$).

---

## Remaining Open Hurdles

1. **Multiple-crossing strata gluing (codim $\ge 2$):** Away from higher-codimension crossings, the bulk order-$t^2$ PDE cancels identically, but at multiple-crossing strata (the quadruple points on $E_i^4$ and the quartic cone $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$ on $E_i^8$), shifted Weierstrass poles collide and require a global algebraic local smoothing model.
2. **Higher-multiplicity ramified covers:** On $E_i^8$, Tier-1 hybrids ($w_1 = 4$, $|\ker(1-i)| = 2$ translates) mirror the 4D multiplicity-2 double cover, while Tier-2 coordinate 4-tori ($w_2 = 64$, $|\ker(1-i)|^2 = 4$ translates) carry multiplicity `16` per translate and need an explicit compatible ramified cover.

---

## Reproduction

Requires Python 3.12+ (pure standard library; zero third-party dependencies, `requirements.txt`). All exact assertions over $\mathbb{Q}(i)$, $\mathbb{Q}$, and $\mathbb{Z}[\dots]$ pass cleanly:

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 verify_eightfold_lci.py
python3 verify_order2_and_spin.py
python3 verify_higher_dim_obstructions.py
```
