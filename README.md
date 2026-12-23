# Erdős Problem #142 — All-Order Gowers Separation, Exact $\mathrm{UT}_{s+1}(\mathbb{Z})$ Nilpotency, Zero-Complex Quadratic Equidistribution, and Pure-Kernel Extremals

[![CI](https://github.com/0thernes/erdos-142-all-order-gowers-nilpotent-extremals/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-all-order-gowers-nilpotent-extremals/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Mathlib-brightgreen.svg)](lean-toolchain)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](VerifyAxioms.lean)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Web:** [`https://0thernes.art`](https://0thernes.art)  
**Version:** `1.0.0` (22 December 2026)  
**Toolchain:** Standalone **Zero-Mathlib** Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]` across all 68 audited crown declarations, `lake env leanchecker --fresh` exit `0`) + AST-audited zero-float exact-integer Python 3 oracle.

> **Honest Epistemic Boundary:** **Erdős Problem #142 (\$10,000) remains OPEN.** This work is unrefereed and AI-assisted under human direction. It does **not** prove asymptotic integer $r_3(N)$, $r_4(N)$, or $r_k(N)$ upper bounds or solve asymptotic Singularities `S1–S5`; see [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md).

---

## Executive Summary of Machine-Checked Results (6 Modules · 10 Lean Files · 68 Audited Crowns)

| Phase / Module | Headline Machine-Checked Theorems | Key Mathematical Scope |
| :--- | :--- | :--- |
| **P3 · `P3BourgainBohrAndOddPrimeU3.lean`** | `bourgain_regular_bohr_radius_exists`, `all_k_modular_ap_is_integer_ap`, `freiman_k_isomorphism_sufficient`, `freiman_k_isomorphism_sharp`, `odd_prime_u3_cocycle_symmetry`, `odd_prime_exact_quadratic_integration`, `exact_integer_u3_eq_sum_u2_deriv`, `popular_shift_density_extraction` | Unconditional discrete Bourgain regular Bohr radius; **ALL-$k$** no-wrap $k$-AP transfer at $P \ge 2N-1$ vs. sharp Freiman $k$-sumset isomorphism threshold $P \ge k(N-1)+1$; **ALL-odd-prime** $U^3$ cocycle symmetry & exact quadratic integration $\phi(x) \equiv \phi(0) + 2^{-1} B(x,x) + L(x) \pmod p$. |
| **P4-M03 · `P4QuadraticFactorEquidistributionM03.lean`** | `green_tao_quadratic_equidistribution_zero_complex`, `multi_quadratic_factor_equidistribution`, `kazhdan_ziegler_cubic_bias_to_derivative_identity`, `cubic_trilinear_third_diff_and_fourth_vanish`, `quadratic_rank_regularization_linear_cost`, `adversarial_vacuous_unit_density_step_refuted`, `m03_multiplicative_halting_reduction` | **Zero-complex** exact-integer Green–Tao single & multi-quadratic factor equidistribution; Kazhdan–Ziegler cubic-bias-to-derivative identity; linear-cost rank regularization $\le d_1 + 2 d_2 R$; adversarial unit-density refutation + non-vacuous `REDUCTION_ONLY` M03 halting bridge. |
| **P4-M04 · `P4NilBohrCarryAndHeisenbergM04.lean`** | `bracket_quadratic_carry_free_diff2_zero`, `diff3_zero`, `bracket_carry_event_exact_telescoping_bound`, `ut_all_s_is_s_step_nilpotent`, `elemTransv_comm`, `ut_all_s_exact_class_witness` | Carry-free bracket-quadratic $\Delta^2 = \Delta^3 = 0$ & exact carry-event telescoping; **ALL-$s \ge 1$ EXACT NILPOTENCY CLASS $= s$ OF $\mathrm{UT}_{s+1}(\mathbb{Z})$** (every $(s+1)$-fold commutator $= I$ AND explicit $(s-1)$-fold transvection commutator $= E_{0,s} \ne I$). |
| **P5 · `P5SingularitiesS1toS5Deep.lean`** | `all_order_gowers_strict_separation`, `all_dim_corners_from_ap_free`, `freiman_exact_2n_minus_1_iff_ap`, `pet_induction_well_founded_termination`, `integer_lp_convexity_gap_all_p`, `kelley_meka_log_loss_accounting_law`, `dossier_portal1_definability_separation` | **ALL-$s \ge 1$ STRICT GOWERS SEPARATION $U^s < U^{s+1} = 1$** on $\mathbb{F}_2^s$ via $2^{s+1} > 2^s$ pigeonhole; **ALL-$d \ge 1$** corner-to-$(d+1)$-AP lift; Freiman exact $|A+A|=2n-1 \iff \text{AP}$; well-founded PET induction termination; **ALL-$p \ge 2$** $d M^2$ Behrend curvature lock; Kelley–Meka log-loss accounting law $\theta_3 = 1/(a+b)$; Portal I definability separation. |
| **P6 · `P6HigherOrderDualityOS.lean`** | `int_cauchy_schwarz`, `gowers_dual_pairing_identity_all_s`, `gowers_dual_order1_pairing_exact`, `exact_integer_orthogonal_projection`, `anti_uniformity_decomposition_halting` | **ALL-$s$** Gowers dual pairing $\langle f, \mathcal{D}_s f \rangle = U_s^{2^s}(f)$; division-free integer Pythagorean orthogonal projection $\langle r, v \rangle = 0$ and $\|r\|_2^2 + D c^2 = D^2 \|f\|_2^2$; unconditional Koopman–von Neumann energy-increment halting OS. |
| **P0 · `P0NewExtremalsNonAbelianAndShannon.lean`** | `corners_Z7_exact_eq_22`, `paley_exact_269_to_317`, `cubic_sarkozy_p_mod3_eq2_exact_one`, `cubic_sarkozy_exact_7_to_43`, `cubic_sarkozy_exact_61_to_73`, `nonabelian_exact_D12_Dic3_D14`, `nonabelian_exact_order16_quartet`, `nonabelian_exact_F21`, `shannon_six_new_odd_cycles_d8`, `exact_saturation_s3_13_to_17`, `exact_saturation_s4_13_to_15` | **WORLD-FIRST exact $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$**; **6 new Paley primes `269..317`** (`269→8, 277→8, 281→7, 293→8, 313→8, 317→9`, all 31 primes $\le 317$); unconditional **$p \equiv 2 \pmod 3 \implies r_{\mathrm{cube}}(\mathbb{Z}/p\mathbb{Z}) = 1$** + all 9 primes $p \equiv 1 \pmod 3 \le 73$; **8 new non-abelian groups** incl. **`F_21 = C_7 ⋊ C_3` `(7, 7)`**; **6 new $D=8$ Shannon records (`C_31..C_45`)**; exact saturation `s_3(13..16)=4`, sharp jump **`s_3(17)=5`**, `s_4(13..15)=7`. |

---

## Reproduction

```bash
sha256sum --strict -c CHECKSUMS.sha256
python3 -I -B scripts/verify_all_order.py
python3 -I -B scripts/verify_all_order.py --with-lean
```

See [`REPLICATION.md`](REPLICATION.md), [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt), and [`paper/main.pdf`](paper/main.pdf).
