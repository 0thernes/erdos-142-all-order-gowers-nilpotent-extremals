# Statement Fidelity & Anti-Vacuity Audit (`STATEMENT_FIDELITY.md`)

**Repository:** `0thernes/erdos-142-all-order-gowers-nilpotent-extremals` (`v1.0.0`)  
**Toolchain:** Zero-Mathlib Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, `0 sorry`, `0 native_decide`).

## 1. Anti-Vacuity & Adversarial Controls
- **Non-vacuity:** `P4QuadraticFactorEquidistributionM03.m03_reduction_nonvacuous_witness` exhibits an explicit non-trivial concrete realization (`δ₀ = 1, Q = 2, D = 1`) satisfying EVERY hypothesis of `m03_multiplicative_halting_reduction`.
- **Adversarial refutation:** `P4QuadraticFactorEquidistributionM03.adversarial_vacuous_unit_density_step_refuted` formally refutes a naive universal positive density increment at density $1$ (showing `¬ (∀ δ ≤ D, δ < δ + ...)` fails at `δ = D`, catching the exact bug that invalidates careless halting proofs).
- **Sharpness witnesses:**
  - `freiman_k_isomorphism_sharp` proves $P = k(N-1)$ ALWAYS admits distinct $k$-tuples with equal mod-$P$ sum, proving `freiman_k_isomorphism_sufficient` ($P \ge k(N-1)+1$) cannot be lowered by even $1$.
  - `ut_all_s_exact_class_witness` proves $\mathrm{UT}_{s+1}(\mathbb{Z})$ is NOT $(s-1)$-step nilpotent for any $s \ge 1$, making `ut_all_s_is_s_step_nilpotent` exact.
  - `all_order_gowers_strict_separation` pairs $\forall x, h, \text{cube}_{s+1}(\phi_s) = +1$ with an explicit witness cube where $\text{cube}_s(\phi_s) = -1$.
- **Oracle negative controls:** `scripts/verify_all_order.py` verifies maximality of the 22-pt $\mathbb{Z}/7\mathbb{Z}$ witness (all 27 single-point additions create a corner), saturation minimality (removing any single point from `s_3(13..17)` or `s_4(13..15)` witnesses breaks saturation), and live Lean `sorry`-tamper rejection.

## 2. Line-by-Line Statement Fidelity Table

| Lean Declaration | Literal Mathematical Meaning | Scope / Gap Notes |
| :--- | :--- | :--- |
| `P3::bourgain_regular_bohr_radius_exists` | For any Bohr set of size $\le P$ and $M$ nested shells, $\exists j < M$ with $|B(r_{j+1})| \le B \cdot |B(r_j)|$ whenever $P < B^M$ | Exact discrete finite-pigeonhole regularity; no hidden continuous-measure approximations |
| `P3::all_k_modular_ap_is_integer_ap` | For all $k \ge 2$, $N \ge 1$, $P \ge 2N-1$, any $x : \mathrm{Fin}\,k \to [0,N)$ with constant mod-$P$ step is an exact integer $k$-AP | Universal over all $k, N, P$ with zero extra hypotheses |
| `P3::odd_prime_exact_quadratic_integration` | For all odd primes $p$, $n \in \mathbb{N}$, $\phi : \mathbb{F}_p^n \to \mathbb{Z}/p\mathbb{Z}$ with $\Delta_h \phi(x) \equiv B(h,x) + c(h)$ has symmetric $B$ and $\phi(x) \equiv \phi(0) + 2^{-1}B(x,x) + L(x)$ with $L$ additive | Uses exact $2^{-1} = (p+1)/2$; works for every odd $p$ (not just prime $p$, in fact every odd $p \ge 1$!) |
| `P4M03::green_tao_quadratic_equidistribution_zero_complex` | For any finite abelian group $G$ and map $Q : G \to \mathrm{Fin}\,p$, $p \sum_c |Q^{-1}(c)|^2 \le |G|^2 + (p-1)(R|G| + |G|K)$ given $\le R$ trivial-derivative shifts and off-kernel derivative bound $K$ | Pure integer, zero complex exponentials, zero Mathlib |
| `P4M04::ut_all_s_is_s_step_nilpotent` & `ut_all_s_exact_class_witness` | For ALL $s \ge 1$, $(s+1)$-fold commutators in $\mathrm{UT}_{s+1}(\mathbb{Z})$ equal $I$, while an explicit $(s-1)$-fold transvection commutator equals $E_{0,s} \ne I$ | Unconditional over ALL $s \in \mathbb{N}$ (exact nilpotency class $= s$) |
| `P5::all_order_gowers_strict_separation` | For ALL $s \ge 0$, $\phi_s(x) = -1$ iff $x = \mathbf{1}$ on $\mathbb{F}_2^s$ has every $(s+1)$-cube product $= +1$ and an explicit $s$-cube product $= -1$ | Unconditional over ALL $s \in \mathbb{N}$; proves $U^s < U^{s+1} = 1$ for every $s \ge 1$ |
| `P5::freiman_exact_2n_minus_1_iff_ap` | For every strictly sorted integer list $A$ of length $n \ge 2$, $|A+A| \ge 2n-1$ and $|A+A|=2n-1 \iff A$ is an AP | Exact integer list formulation; `StrictSorted` ensures canonical deduped set |
| `P5::integer_lp_convexity_gap_all_p` | For all $p \ge 2$ and $0 \le b \le a$, $(a+b)^p + (a-b)^p \ge 2a^p + p(p-1)a^{p-2}b^2$ | Unconditional integer inequality explaining the $d M^2$ Behrend curvature lock across all $L^p$ norms |
| `P6::gowers_dual_pairing_identity_all_s` | For all $N, s \in \mathbb{N}$ and $f : \mathrm{Fin}\,N \to \mathbb{Z}$, $\langle f, \mathcal{D}_s f \rangle = U_s^{2^s}(f)$ | Exact unnormalized integer identity for every order $s \ge 0$ |
| `P0::cubic_sarkozy_p_mod3_eq2_exact_one` | For every prime $p \equiv 2 \pmod 3$, every residue mod $p$ is a cube and every cube-difference-free subset of $\mathbb{Z}/p\mathbb{Z}$ has size $\le 1$ | Unconditional infinite family proved via zero-Mathlib Fermat's Little Theorem |
| `P0::corners_Z7_exact_eq_22` | Exact $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$ (22-pt witness + affine orbit cover + exhaustive bitmask B&B refuting $\ge 23$) | Pure-kernel `decide +kernel`; finite $N = 7$ only |
| `P0::shannon_six_new_odd_cycles_d8` | Exact proved-sound independent sets in $C_n^{\boxtimes 8}$ for $n \in \{31,35,39,41,43,45\}$ plus exact 8th-power integer inequalities | Direct `HasCycleStrongPowIndep` witness function via `cyclic_quotient_packing_d8` |
