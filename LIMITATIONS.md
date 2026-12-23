# Explicit Limitations & Honest Epistemic Boundaries (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)

1. **Erdős Problem #142 (\$10,000) Remains OPEN:** Nothing in this repository proves an asymptotic formula $r_k(N) \sim g_k(N)$ for any $k \ge 3$.
2. **Unconditional Asymptotic Integer Upper Bounds Remain External:**
   - $r_3(N)$ (`M01`): Kelley–Meka (2023), Bloom–Sisask (2023), Raghavan (2026), and Fei (2026) lead unconditional asymptotic bounds on $[N]$.
   - $r_4(N)$ (`M03`): Green–Tao (2017) holds the unconditional integer record $N / (\log N)^c$; our `m03_multiplicative_halting_reduction` is explicitly tagged **`REDUCTION_ONLY`** (proving clean termination and non-vacuity of the density-increment engine under an abstract increment oracle, not constructing a new unconditional analytic inverse theorem on $[N]$).
   - $r_k(N)$ for $k \ge 5$ (`M04`): Leng–Sah–Sawhney (2024) holds the unconditional integer record $N \exp(-(\log \log N)^{c_k})$.
3. **Asymptotic Singularities `S1–S5` Remain Open:**
   - Exact 2D corners $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$ and all-dimension corner-to-$(d+1)$-AP projection do not improve Shkredov/Jaber–Liu–Lovett–Ostuni–Sawhney asymptotic 2D/3D corner upper bounds (`S1`).
   - Exact Freiman $|A+A|=2|A|-1 \iff \text{AP}$ does not prove the Polynomial Freiman–Ruzsa conjecture over $\mathbb{Z}$ (`S2`).
   - Exact Paley/cubic-residue Sárközy finite prime records and PET well-founded termination do not improve Peluse–Prendiville or Naslund asymptotic bounds (`S3`).
   - All-order strict separation $U^s < U^{s+1}$ on $\mathbb{F}_2^s$ and all-$s$ exact nilpotency of $\mathrm{UT}_{s+1}(\mathbb{Z})$ do not prove a polynomial-bound $U^{s+1}(\mathbb{Z}/N\mathbb{Z})$ inverse theorem (`S4`).
   - The all-$p \ge 2$ $d M^2$ Behrend curvature lock and Kelley–Meka log-loss accounting law clarify structural barriers on separable convex norms and density-increment budgets, rather than closing the exponent gap between $1/4$ and $1/2$ (`S5`).
4. **Finite Search Scope & Orbit Reduction Boundaries:**
   - `corners_Z7_exact_eq_22` uses pure-kernel bitmask B&B (`decide +kernel`) over all 5 affine-group row-0 orbit representatives `[15, 23, 31, 63, 127]` after kernel-verifying orbit completeness over all 128 masks of size $\ge 4$; the pigeonhole implication ($|A| \ge 23$ across 7 rows forces a row of size $\ge 4$) and affine corner-preservation are verified mathematically in the paper and oracle.
   - `verifyPaleyExact`, `verifyCubeExact`, `verifyNonAbelianExact`, and `verifySatExact` pair proved-sound B&B engines (`paleyNoIS_sound`, `paleyNoISFast_eq_paleyNoIS`, `hyperNoIS_sound`) with `decide +kernel` finite certifications for the stated finite moduli/groups only.
   - The 6 new $D = 8$ Shannon capacity records (`C_31..C_45`) prove lower bounds via `cyclic_quotient_packing_d8` + `checkWideRec_sound`; they do not address $C_7$ (Tao 9a) or $C_{11}..C_{27}$.
5. **No Peer Review Claim:** This work is an independent, AI-assisted research package and has **not** undergone formal journal peer review.
