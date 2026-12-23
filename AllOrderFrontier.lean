/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Root aggregator (`AllOrderFrontier.lean`) for:
  `erdos-142-all-order-gowers-nilpotent-extremals` (v1.0.0)
Imports all 6 standalone zero-Mathlib Lean 4.36.0 modules spanning Phases P0, P3, P4, P5, P6:
  1. `P3BourgainBohrAndOddPrimeU3` — Bourgain regular Bohr radius, universal all-k no-wrap k-AP
     transfer (`P ≥ 2N - 1`), sharp Freiman k-isomorphism (`P ≥ k(N-1)+1`), all-odd-prime U³
     exact quadratic integration, and exact integer U³ → Δ_h U² popular-shift extraction.
  2. `P4QuadraticFactorEquidistributionM03` — Zero-complex Green–Tao quadratic & multi-quadratic
     factor equidistribution, Kazhdan–Ziegler cubic-bias-to-derivative identity, linear-cost
     rank regularization (`≤ 2 d₂ R`), and non-vacuous M03 multiplicative halting reduction.
  3. `P4NilBohrCarryAndHeisenbergM04` — Bracket-quadratic carry-free Δ²=Δ³=0 & exact carry-event
     telescoping, plus ALL-`s ≥ 1` exact `s`-step nilpotency of `UT_{s+1}(ℤ)` with matching
     `(s-1)`-fold transvection commutator witness.
  4. `P5SingularitiesS1toS5Deep` — ALL-`s ≥ 1` strict Gowers separation `U^s < U^{s+1}` on `𝔽₂^s`,
     all-dimension `d ≥ 1` corner-to-(d+1)-AP transfer, Freiman exact `|A+A| = 2n-1 ↔ AP`,
     well-founded PET induction termination, all-`p ≥ 2` `d M²` Behrend curvature lock,
     Kelley–Meka log-loss accounting law, and Portal I definability separation.
  5. `P6HigherOrderDualityOS` — Canonical all-order Gowers dual function `𝒟_s f` pairing identity
     `⟨f, 𝒟_s f⟩ = U_s^{2^s}(f)`, exact order-1 pairing, exact integer Pythagorean orthogonal
     projection, and anti-uniformity energy-increment halting OS.
  6. `P0NewExtremalsNonAbelianAndShannon` — World-first pure-kernel exact `c₂(ℤ/7ℤ) = 22`,
     8 new non-abelian groups (incl. `F₂₁ = C₇ ⋊ C₃` `(7, 7)`), 6 new Paley–Sárközy primes
     `269..317`, unconditional `p ≡ 2 (mod 3) ⇒ r_cube(ℤ/pℤ) = 1` + 9 primes `p ≡ 1 (mod 3) ≤ 73`,
     6 new `D = 8` odd-cycle Shannon records (`C₃₁..C₄₅`), and exact saturation `s₃(13..16)=4`,
     sharp jump `s₃(17)=5`, and `s₄(13..15)=7`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import AllOrderFrontier.P3BourgainBohrAndOddPrimeU3
import AllOrderFrontier.P4QuadraticFactorEquidistributionM03
import AllOrderFrontier.P4NilBohrCarryAndHeisenbergM04
import AllOrderFrontier.P5SingularitiesS1toS5Deep
import AllOrderFrontier.P6HigherOrderDualityOS
import AllOrderFrontier.P0NewExtremalsNonAbelianAndShannon
