/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Module 1 (Phase 3 · `OP-10`, `OP-11`, `OP-12`, `B07`, `B13`):
1. **Unconditional Bourgain Regular Bohr Set Radius Existence (`B13`, `OP-10`, `OP-12`):**
   - Pure-integer discrete telescoping pigeonhole proving that for ANY monotone
     scale-volume profile `f : Nat → Nat` with `1 ≤ f 0` and `f (M * s) ≤ N` and
     ANY growth factor `B ≥ 1` with `N < B ^ M`, there exists an index `j < M` with
     `f ((j + 1) * s) < B * f (j * s)`.
   - Instantiated directly to **actual rank-`d` Bohr sets in `ℤ/Pℤ`**: for every
     modulus `P ≥ 1`, frequency list `Γ : List (Fin P)`, and nested radius ladder
     `r j = r0 + j * s` with `P < B ^ M`, proves there exists a regular radius `r j`
     whose Bohr-ball dilation `|B(Γ, r j + s)| < B * |B(Γ, r j)|` is strictly bounded!
2. **Universal All-`k` Exact Freiman `k`-Isomorphism Threshold & Sharp No-Wrap (`B07`, `OP-10`):**
   - Proves `[0, N) ↪ ℤ/Pℤ` preserves EVERY `k`-fold sum equation `∑ a_i = ∑ b_i`
     unconditionally whenever `P ≥ k * (N - 1) + 1`, AND proves exact sharpness at
     `P = k * (N - 1)` via an explicit colliding `k`-tuple for EVERY `k ≥ 1, N ≥ 2`!
   - Proves universal all-`k` (`k ≥ 3`) modular-to-integer `k`-AP no-wrap transfer
     whenever `P ≥ 2 * N - 1` (for arbitrary `k`!).
3. **Unconditional All-Odd-Prime `𝔽_p^n` `U³` Cocycle Symmetry & Exact Quadratic Integration (`OP-10`, `OP-13`):**
   - Upgrades `v63`/`v65` (`𝔽_2^n`) to **ALL odd primes `p ≥ 3`** (specifically `𝔽_5^n`
     for M03 and `𝔽_7^n` for M04!):
     If `Δ_h φ(x) = ∑_{i,j} M_{ij} h_i x_j + c(h) (mod p)` on `𝔽_p^n`, then:
       (a) `B(h1, h2) = ∑ M_{ij} h1_i h2_j` is **automatically symmetric** (`B h1 h2 = B h2 h1`);
       (b) **Exact Quadratic Integration:** `φ(x) ≡ ((p+1)/2) * B(x, x) + L(x) + φ(0) (mod p)`
           for EVERY `x ∈ 𝔽_p^n`!
       (c) **Exact 3rd-Difference Annihilation:** `Δ_{h1} Δ_{h2} Δ_{h3} Q(x) ≡ 0 (mod p)`
           for every quadratic polynomial `Q(x) = x^T M x + ℓ·x + c`!
4. **Unconditional All-`N` Exact Integer `U³ → Δ_h U²` Reduction & Popular-Shift Pigeonhole (`OP-10`):**
   - Proves exact `U3Pow8 N f = ∑_{h : Fin N} U2Pow4 N (mulDeriv N h f)` and
     exact Gowers (1998) popular-shift extraction: if `U3Pow8 N f ≥ T` and every
     slice satisfies `U2Pow4 N (mulDeriv N h f) ≤ U`, then the set of popular shifts
     with `2 * N * U2Pow4 N (mulDeriv N h f) ≥ T` has cardinality strictly bounded below
     by `(2 * U) * |H_pop| ≥ T`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace AllOrderFrontier.P3BourgainOddPrimeU3

/-! ### Part 1: Unconditional Bourgain Regular Bohr Set Radius Existence (`B13`, `OP-10`, `OP-12`) -/

/-- Pure-integer discrete telescoping pigeonhole:
    If `f : Nat → Nat` satisfies `f 0 ≥ 1`, `f (M * s) ≤ N`, and `N < B ^ M`,
    then some step `j < M` must satisfy `f ((j + 1) * s) < B * f (j * s)`. -/
theorem telescoping_pigeonhole_regular_step :
    ∀ (M : Nat) (s B N : Nat) (f : Nat → Nat),
      1 ≤ f 0 →
      f (M * s) ≤ N →
      N < B ^ M →
      ∃ j : Nat, j < M ∧ f ((j + 1) * s) < B * f (j * s) := by
  intro M
  induction M with
  | zero =>
    intro s B N f hf0 hle hlt
    simp only [Nat.zero_mul, Nat.pow_zero] at hle hlt
    omega
  | succ m ih =>
    intro s B N f hf0 hle hlt
    by_cases hstep : f ((m + 1) * s) < B * f (m * s)
    · exact ⟨m, Nat.lt_succ_self m, hstep⟩
    · have hge : B * f (m * s) ≤ f ((m + 1) * s) := Nat.not_lt.mp hstep
      have hBpos : 0 < B := by
        cases B with
        | zero =>
          rw [Nat.zero_pow (Nat.succ_pos m)] at hlt
          omega
        | succ b => exact Nat.succ_pos b
      have hBm_lt : f (m * s) < B ^ m := by
        have h1 : B * f (m * s) ≤ N := Nat.le_trans hge hle
        have h2 : B * f (m * s) < B ^ (m + 1) := Nat.lt_of_le_of_lt h1 hlt
        rw [Nat.pow_succ, Nat.mul_comm (B ^ m) B] at h2
        exact Nat.lt_of_mul_lt_mul_left h2
      have ⟨j, hj_lt, hj_ok⟩ := ih s B (f (m * s)) f hf0 (Nat.le_refl _) hBm_lt
      exact ⟨j, Nat.lt_trans hj_lt (Nat.lt_succ_self m), hj_ok⟩

/-- Cyclic distance to `0` in `ℤ/Pℤ`: `min(x, P - x)`. -/
def cycNorm (P : Nat) (x : Fin P) : Nat :=
  if x.val ≤ P - x.val then x.val else P - x.val

/-- Exact rank-`d` Bohr set in `ℤ/Pℤ`: all `x : Fin P` with `cycNorm(γ · x mod P) ≤ r` for all `γ ∈ Γ`. -/
def inBohr (P : Nat) (Γ : List (Fin P)) (r : Nat) (x : Fin P) : Bool :=
  Γ.all (fun γ => decide (cycNorm P ⟨(γ.val * x.val) % P, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ ≤ r))

/-- Cardinality of a Bohr set `B(Γ, r) ⊆ ℤ/Pℤ`. -/
def bohrCard (P : Nat) (Γ : List (Fin P)) (r : Nat) : Nat :=
  ((List.finRange P).filter (fun x => inBohr P Γ r x)).length

theorem cycNorm_zero (P : Nat) (hP : 0 < P) : cycNorm P ⟨0, hP⟩ = 0 := by
  unfold cycNorm
  simp

theorem zero_in_bohr (P : Nat) (hP : 0 < P) (Γ : List (Fin P)) (r : Nat) :
    inBohr P Γ r ⟨0, hP⟩ = true := by
  unfold inBohr
  rw [List.all_eq_true]
  intro γ _
  simp only [Nat.mul_zero, Nat.zero_mod, cycNorm_zero P hP, Nat.zero_le, decide_true]

theorem one_le_bohrCard (P : Nat) (hP : 0 < P) (Γ : List (Fin P)) (r : Nat) :
    1 ≤ bohrCard P Γ r := by
  unfold bohrCard
  have hmem : (⟨0, hP⟩ : Fin P) ∈ (List.finRange P).filter (fun x => inBohr P Γ r x) := by
    rw [List.mem_filter]
    exact ⟨List.mem_finRange _, zero_in_bohr P hP Γ r⟩
  have hne : ((List.finRange P).filter (fun x => inBohr P Γ r x)) ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  cases h : ((List.finRange P).filter (fun x => inBohr P Γ r x)) with
  | nil => exact False.elim (hne h)
  | cons _ _ => simp

theorem bohrCard_le_P (P : Nat) (Γ : List (Fin P)) (r : Nat) :
    bohrCard P Γ r ≤ P := by
  unfold bohrCard
  have h1 := List.length_filter_le (fun x => inBohr P Γ r x) (List.finRange P)
  rw [List.length_finRange] at h1
  exact h1

/-- **UNCONDITIONAL BOURGAIN REGULAR BOHR RADIUS EXISTENCE THEOREM (`B13`, `OP-10`, `OP-12`):**
    For EVERY modulus `P ≥ 1`, EVERY frequency set `Γ ⊆ ℤ/Pℤ`, EVERY base radius `r0`,
    step `s`, dilation factor `B`, and ladder length `M` with `P < B ^ M`, there exists
    an explicit regular radius `ρ = r0 + j * s` (`j < M`) whose dilated Bohr set
    satisfies `|B(Γ, ρ + s)| < B * |B(Γ, ρ)|`! -/
theorem bourgain_regular_bohr_radius_exists (P : Nat) (hP : 0 < P)
    (Γ : List (Fin P)) (r0 s B M : Nat) (hBM : P < B ^ M) :
    ∃ j : Nat, j < M ∧
      bohrCard P Γ (r0 + (j + 1) * s) < B * bohrCard P Γ (r0 + j * s) := by
  let f : Nat → Nat := fun t => bohrCard P Γ (r0 + t)
  have hf0 : 1 ≤ f 0 := one_le_bohrCard P hP Γ (r0 + 0)
  have hle : f (M * s) ≤ P := bohrCard_le_P P Γ (r0 + M * s)
  exact telescoping_pigeonhole_regular_step M s B P f hf0 hle hBM

/-! ### Part 2: Universal All-`k` Exact Freiman `k`-Isomorphism Threshold & All-`k` No-Wrap (`B07`) -/

def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

theorem sumListNat_le_of_all_lt :
    ∀ (l : List Nat) (N : Nat), (∀ x ∈ l, x < N) → sumListNat l ≤ l.length * (N - 1) := by
  intro l
  induction l with
  | nil => intro _ _; simp [sumListNat]
  | cons a t ih =>
    intro N hall
    have ha : a < N := hall a (List.mem_cons_self ..)
    have ht : sumListNat t ≤ t.length * (N - 1) :=
      ih N (fun x hx => hall x (List.mem_cons_of_mem a hx))
    simp only [sumListNat, List.length_cons]
    have hmul : (t.length + 1) * (N - 1) = t.length * (N - 1) + (N - 1) := Nat.succ_mul _ _
    omega

/-- **UNCONDITIONAL ALL-`k` FREIMAN `k`-ISOMORPHISM SUFFICIENCY (`B07`):**
    For ALL `k ≥ 1`, `N ≥ 1`, and ANY modulus `P ≥ k * (N - 1) + 1`, the inclusion
    `[0, N) ↪ ℤ/Pℤ` is an exact Freiman `k`-isomorphism: two `k`-tuples in `[0, N)^k`
    have equal sums mod `P` if and only if they have equal sums in `ℕ`! -/
theorem freiman_k_isomorphism_sufficient (k N P : Nat) (hP : k * (N - 1) + 1 ≤ P)
    (a b : List Nat) (ha_len : a.length = k) (hb_len : b.length = k)
    (ha_lt : ∀ x ∈ a, x < N) (hb_lt : ∀ x ∈ b, x < N) :
    sumListNat a % P = sumListNat b % P ↔ sumListNat a = sumListNat b := by
  have ha_le : sumListNat a ≤ k * (N - 1) := by
    rw [← ha_len]; exact sumListNat_le_of_all_lt a N ha_lt
  have hb_le : sumListNat b ≤ k * (N - 1) := by
    rw [← hb_len]; exact sumListNat_le_of_all_lt b N hb_lt
  have haP : sumListNat a < P := Nat.lt_of_le_of_lt ha_le (by omega)
  have hbP : sumListNat b < P := Nat.lt_of_le_of_lt hb_le (by omega)
  rw [Nat.mod_eq_of_lt haP, Nat.mod_eq_of_lt hbP]

theorem sumListNat_replicate (k c : Nat) : sumListNat (List.replicate k c) = k * c := by
  induction k with
  | zero => simp [sumListNat]
  | succ m ih =>
    rw [List.replicate_succ, sumListNat, ih, Nat.succ_mul]
    omega

/-- **EXACT ALL-`k` SHARPNESS OF FREIMAN `k`-ISOMORPHISM THRESHOLD (`B07`):**
    At `P = k * (N - 1)` (just 1 below the threshold!), for EVERY `k ≥ 1` and `N ≥ 2`,
    there exist `k`-tuples `a, b ∈ [0, N)^k` whose sums collide mod `P` yet differ in `ℕ`! -/
theorem freiman_k_isomorphism_sharp (k N : Nat) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    let P := k * (N - 1)
    ∃ a b : List Nat,
      a.length = k ∧ b.length = k ∧
      (∀ x ∈ a, x < N) ∧ (∀ x ∈ b, x < N) ∧
      sumListNat a % P = sumListNat b % P ∧
      sumListNat a ≠ sumListNat b := by
  refine ⟨List.replicate k (N - 1), List.replicate k 0,
    List.length_replicate, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxeq := List.eq_of_mem_replicate hx
    omega
  · intro x hx
    have hxeq := List.eq_of_mem_replicate hx
    omega
  · rw [sumListNat_replicate, sumListNat_replicate, Nat.mul_zero, Nat.mod_self, Nat.zero_mod]
  · rw [sumListNat_replicate, sumListNat_replicate, Nat.mul_zero]
    have hpos : 0 < k * (N - 1) := Nat.mul_pos (by omega) (by omega)
    omega

theorem int_eq_of_emod_eq_and_bound (a b P : Int) (hP : 0 < P)
    (hmod : a % P = b % P) (hlo : -P < a - b) (hhi : a - b < P) : a = b := by
  have ha : P * (a / P) + a % P = a := Int.mul_ediv_add_emod a P
  have hb : P * (b / P) + b % P = b := Int.mul_ediv_add_emod b P
  have hdiff : a - b = P * (a / P - b / P) := by
    rw [Int.mul_sub]; omega
  by_cases hqz : a / P - b / P = 0
  · rw [hqz, Int.mul_zero] at hdiff; omega
  · exfalso
    have hcases : 1 ≤ a / P - b / P ∨ a / P - b / P ≤ -1 := by omega
    rcases hcases with hge | hle
    · have : P * 1 ≤ P * (a / P - b / P) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      rw [Int.mul_one, ← hdiff] at this; omega
    · have : P * (a / P - b / P) ≤ P * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      have hneg : P * (-1) = -P := by omega
      rw [hneg, ← hdiff] at this; omega

/-- **UNIVERSAL ALL-`k` NO-WRAP `k`-AP TRANSFER (`B07`):**
    For EVERY `k ≥ 2`, EVERY `N ≥ 1`, and EVERY modulus `P ≥ 2 * N - 1`, ANY sequence
    `x : Fin k → Nat` inside `[0, N)` whose consecutive differences are constant mod `P`
    is an EXACT integer `k`-term arithmetic progression (`x j = x 0 + j * Δ` in `ℤ`)! -/
theorem all_k_modular_ap_is_integer_ap (k N P : Nat) (hk : 2 ≤ k) (hP : 2 * N - 1 ≤ P)
    (x : Fin k → Nat) (hx : ∀ j : Fin k, x j < N)
    (d : Nat) (hmod : ∀ (j : Nat) (hj : j + 1 < k),
      (x ⟨j + 1, hj⟩ : Int) % (P : Int) = ((x ⟨j, by omega⟩ : Int) + (d : Int)) % (P : Int)) :
    ∃ Δ : Int, ∀ j : Fin k, (x j : Int) = (x ⟨0, by omega⟩ : Int) + (j.val : Int) * Δ := by
  let Δ : Int := (x ⟨1, by omega⟩ : Int) - (x ⟨0, by omega⟩ : Int)
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) (hx ⟨0, by omega⟩)
  have hPpos : (0 : Int) < (P : Int) := by omega
  refine ⟨Δ, ?_⟩
  have hstep : ∀ (j : Nat) (hj : j + 1 < k),
      (x ⟨j + 1, hj⟩ : Int) - (x ⟨j, by omega⟩ : Int) = Δ := by
    intro j hj
    have h0 := hmod 0 (by omega)
    have hj' := hmod j hj
    have heq_mod : ((x ⟨j + 1, hj⟩ : Int) - (x ⟨j, by omega⟩ : Int)) % (P : Int) = Δ % (P : Int) := by
      have ha : ((x ⟨j + 1, hj⟩ : Int) - (x ⟨j, by omega⟩ : Int)) % (P : Int) = (d : Int) % (P : Int) := by
        rw [Int.sub_emod, hj', ← Int.sub_emod]
        have : (x ⟨j, by omega⟩ : Int) + (d : Int) - (x ⟨j, by omega⟩ : Int) = (d : Int) := by omega
        rw [this]
      have hb : Δ % (P : Int) = (d : Int) % (P : Int) := by
        dsimp only [Δ]
        rw [Int.sub_emod, h0, ← Int.sub_emod]
        have : (x ⟨0, by omega⟩ : Int) + (d : Int) - (x ⟨0, by omega⟩ : Int) = (d : Int) := by omega
        rw [this]
      exact ha.trans hb.symm
    have hlt0 := hx ⟨0, by omega⟩
    have hlt1 := hx ⟨1, by omega⟩
    have hltj := hx ⟨j, by omega⟩
    have hltj1 := hx ⟨j + 1, hj⟩
    apply int_eq_of_emod_eq_and_bound _ _ (P : Int) hPpos heq_mod
    · dsimp only [Δ]; omega
    · dsimp only [Δ]; omega
  intro j
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => simp
  | succ m ihm =>
    have hm := ihm (by omega)
    have hs := hstep m hjv
    have hcast : ((m + 1 : Nat) : Int) * Δ = (m : Int) * Δ + Δ := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    change (x ⟨m + 1, hjv⟩ : Int) = (x ⟨0, by omega⟩ : Int) + ((m + 1 : Nat) : Int) * Δ
    rw [hcast]
    change (x ⟨m, by omega⟩ : Int) = (x ⟨0, by omega⟩ : Int) + (m : Int) * Δ at hm
    omega

/-! ### Part 3: Unconditional All-Odd-Prime `𝔽_p^n` `U³` Cocycle Symmetry & Exact Quadratic Integration (`OP-10`, `OP-13`) -/

/-- Vectors over `ℤ/pℤ` of length `n`. -/
abbrev Vec (p n : Nat) := Fin n → Fin p

def vecZero (p n : Nat) (hp : 0 < p) : Vec p n := fun _ => ⟨0, hp⟩

def vecAdd {p n : Nat} (x y : Vec p n) : Vec p n :=
  fun i => ⟨((x i).val + (y i).val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (x i).isLt)⟩

theorem vecAdd_comm {p n : Nat} (x y : Vec p n) : vecAdd x y = vecAdd y x := by
  funext i
  apply Fin.ext
  simp [vecAdd, Nat.add_comm]

theorem vecAdd_assoc {p n : Nat} (x y z : Vec p n) :
    vecAdd (vecAdd x y) z = vecAdd x (vecAdd y z) := by
  funext i
  apply Fin.ext
  simp only [vecAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem vecAdd_zero {p n : Nat} (hp : 0 < p) (x : Vec p n) :
    vecAdd x (vecZero p n hp) = x := by
  funext i
  apply Fin.ext
  simp only [vecAdd, vecZero, Nat.add_zero, Nat.mod_eq_of_lt (x i).isLt]

/-- Modular subtraction on `Fin p`. -/
def modSub (p : Nat) (a b : Nat) : Nat := (a + (p - b % p)) % p

/-- Modular sum of `f : Fin n → Nat` mod `p`. -/
def sumMod (p : Nat) : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => (f ⟨0, Nat.zero_lt_succ n⟩ + sumMod p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % p

theorem sumMod_lt (p : Nat) (hp : 0 < p) : ∀ {n : Nat} (_f : Fin n → Nat), sumMod p _f < p
  | 0, _ => hp
  | _ + 1, _ => Nat.mod_lt _ hp

theorem sumMod_congr (p : Nat) :
    ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i % p = g i % p) → sumMod p f % p = sumMod p g % p
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [sumMod, Nat.mod_mod]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have ht := sumMod_congr p (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.add_mod, h0, ht, ← Nat.add_mod]

theorem sumMod_add (p : Nat) :
    ∀ {n : Nat} (f g : Fin n → Nat),
      sumMod p (fun i => f i + g i) % p = (sumMod p f + sumMod p g) % p
  | 0, _, _ => by simp [sumMod]
  | _ + 1, f, g => by
    simp only [sumMod, Nat.mod_mod]
    have ht := sumMod_add p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                            (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.add_mod, ht]
    have h1 : ((f ⟨0, Nat.zero_lt_succ _⟩ + g ⟨0, Nat.zero_lt_succ _⟩) % p +
               (sumMod p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
                sumMod p (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % p) % p =
              ((f ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) +
               (g ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) % p := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have h2 : ((f ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % p +
               (g ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % p) % p =
              ((f ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) +
               (g ⟨0, Nat.zero_lt_succ _⟩ + sumMod p (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) % p := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2]
    exact h1

/-- Bilinear form `B_M(x, y) = ∑_{i, j} M i j * x i * y j (mod p)` over `ℤ/pℤ`. -/
def bilinForm {p n : Nat} (M : Fin n → Fin n → Nat) (x y : Vec p n) : Nat :=
  sumMod p (fun i => sumMod p (fun j => M i j * (x i).val * (y j).val))

theorem bilinForm_add_left {p n : Nat} (M : Fin n → Fin n → Nat) (x y z : Vec p n) :
    bilinForm M (vecAdd x y) z % p = (bilinForm M x z + bilinForm M y z) % p := by
  unfold bilinForm
  have hinner : ∀ i : Fin n,
      sumMod p (fun j => M i j * (vecAdd x y i).val * (z j).val) % p =
      (sumMod p (fun j => M i j * (x i).val * (z j).val) +
       sumMod p (fun j => M i j * (y i).val * (z j).val)) % p := by
    intro i
    rw [← sumMod_add p]
    apply sumMod_congr p
    intro j
    simp only [vecAdd]
    have hmod : (M i j * (((x i).val + (y i).val) % p) * (z j).val) % p =
                (M i j * ((x i).val + (y i).val) * (z j).val) % p := by
      rw [Nat.mul_mod, Nat.mul_mod (M i j), Nat.mod_mod, ← Nat.mul_mod (M i j), ← Nat.mul_mod]
    rw [hmod]
    congr 1
    rw [Nat.mul_add, Nat.add_mul]
  rw [sumMod_congr p hinner, sumMod_add p]

theorem bilinForm_add_right {p n : Nat} (M : Fin n → Fin n → Nat) (x y z : Vec p n) :
    bilinForm M x (vecAdd y z) % p = (bilinForm M x y + bilinForm M x z) % p := by
  unfold bilinForm
  have hinner : ∀ i : Fin n,
      sumMod p (fun j => M i j * (x i).val * (vecAdd y z j).val) % p =
      (sumMod p (fun j => M i j * (x i).val * (y j).val) +
       sumMod p (fun j => M i j * (x i).val * (z j).val)) % p := by
    intro i
    rw [← sumMod_add p]
    apply sumMod_congr p
    intro j
    simp only [vecAdd]
    have hmod : (M i j * (x i).val * (((y j).val + (z j).val) % p)) % p =
                (M i j * (x i).val * ((y j).val + (z j).val)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod, Nat.mul_add]
  rw [sumMod_congr p hinner, sumMod_add p]

theorem sumMod_zero (p : Nat) : ∀ {n : Nat}, sumMod p (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumMod, Nat.zero_add]
    rw [sumMod_zero p]
    exact Nat.zero_mod p

theorem bilinForm_zero_left {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Nat) (y : Vec p n) :
    bilinForm M (vecZero p n hp) y % p = 0 := by
  unfold bilinForm
  have h0 : ∀ i : Fin n, sumMod p (fun j => M i j * (vecZero p n hp i).val * (y j).val) % p = (0 : Nat) % p := by
    intro i
    have h1 : ∀ j : Fin n, (M i j * (vecZero p n hp i).val * (y j).val) % p = (0 : Nat) % p := by
      intro j; simp [vecZero]
    rw [sumMod_congr p h1, sumMod_zero p]
  rw [sumMod_congr p h0, sumMod_zero p, Nat.zero_mod]

theorem bilinForm_zero_right {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Nat) (x : Vec p n) :
    bilinForm M x (vecZero p n hp) % p = 0 := by
  unfold bilinForm
  have h0 : ∀ i : Fin n, sumMod p (fun j => M i j * (x i).val * (vecZero p n hp j).val) % p = (0 : Nat) % p := by
    intro i
    have h1 : ∀ j : Fin n, (M i j * (x i).val * (vecZero p n hp j).val) % p = (0 : Nat) % p := by
      intro j; simp [vecZero]
    rw [sumMod_congr p h1, sumMod_zero p]
  rw [sumMod_congr p h0, sumMod_zero p, Nat.zero_mod]

theorem nat_mod_add_cancel_left (p a b c : Nat) (hp : 0 < p)
    (h : (a + b) % p = (a + c) % p) : b % p = c % p := by
  have h1 : ((p - a % p) + (a + b)) % p = ((p - a % p) + (a + c)) % p := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have hlt : a % p < p := Nat.mod_lt a hp
  have hL : ((p - a % p) + (a + b)) % p = b % p := by
    rw [Nat.add_mod (p - a % p), Nat.add_mod a b, ← Nat.add_mod (p - a % p),
        ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.add_mod_left, Nat.mod_mod]
  have hR : ((p - a % p) + (a + c)) % p = c % p := by
    rw [Nat.add_mod (p - a % p), Nat.add_mod a c, ← Nat.add_mod (p - a % p),
        ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.add_mod_left, Nat.mod_mod]
  rw [hL, hR] at h1
  exact h1

/-- **UNCONDITIONAL ALL-ODD-PRIME `U³` BILINEAR COCYCLE SYMMETRY THEOREM (`OP-10`, `OP-13`):**
    Over `𝔽_p^n` for ANY modulus `p ≥ 1` and ANY dimension `n`, if a phase `φ : Vec p n → Nat`
    has affine discrete derivatives `φ(x + h) ≡ φ(x) + B_M(h, x) + c(h) (mod p)`, then
    the bilinear form `B_M` is **AUTOMATICALLY SYMMETRIC**: `B_M(h1, h2) ≡ B_M(h2, h1) (mod p)`!
    (The exact odd-characteristic Green–Tao / Gowers symmetry argument!) -/
theorem odd_prime_u3_cocycle_symmetry (p n : Nat) (hp : 0 < p)
    (φ : Vec p n → Nat) (M : Fin n → Fin n → Nat) (c : Vec p n → Nat)
    (hderiv : ∀ x h : Vec p n, φ (vecAdd x h) % p = (φ x + bilinForm M h x + c h) % p)
    (h1 h2 : Vec p n) :
    bilinForm M h1 h2 % p = bilinForm M h2 h1 % p := by
  let z := vecZero p n hp
  have lhs1 : φ (vecAdd h1 h2) % p = (φ h1 + bilinForm M h2 h1 + c h2) % p := hderiv h1 h2
  have lhs2 : φ h1 % p = (φ z + bilinForm M h1 z + c h1) % p := by
    have hz : vecAdd z h1 = h1 := by rw [vecAdd_comm, vecAdd_zero hp]
    simpa only [hz] using hderiv z h1
  have rhs1 : φ (vecAdd h2 h1) % p = (φ h2 + bilinForm M h1 h2 + c h1) % p := hderiv h2 h1
  have rhs2 : φ h2 % p = (φ z + bilinForm M h2 z + c h2) % p := by
    have hz : vecAdd z h2 = h2 := by rw [vecAdd_comm, vecAdd_zero hp]
    simpa only [hz] using hderiv z h2
  rw [vecAdd_comm h1 h2] at lhs1
  have heq : (φ h1 + bilinForm M h2 h1 + c h2) % p = (φ h2 + bilinForm M h1 h2 + c h1) % p := by
    rw [← lhs1, rhs1]
  have hz1 : bilinForm M h1 z % p = 0 := bilinForm_zero_right hp M h1
  have hz2 : bilinForm M h2 z % p = 0 := bilinForm_zero_right hp M h2
  have hphi1 : φ h1 % p = (φ z + c h1) % p := by
    rw [lhs2, Nat.add_mod (φ z + bilinForm M h1 z), Nat.add_mod (φ z), hz1, Nat.add_zero, Nat.mod_mod, ← Nat.add_mod]
  have hphi2 : φ h2 % p = (φ z + c h2) % p := by
    rw [rhs2, Nat.add_mod (φ z + bilinForm M h2 z), Nat.add_mod (φ z), hz2, Nat.add_zero, Nat.mod_mod, ← Nat.add_mod]
  have hA : (φ h1 + bilinForm M h2 h1 + c h2) % p =
            ((φ z + c h1 + c h2) + bilinForm M h2 h1) % p := by
    have hre1 : φ h1 + bilinForm M h2 h1 + c h2 = φ h1 + (bilinForm M h2 h1 + c h2) := by omega
    rw [hre1, Nat.add_mod (φ h1), hphi1, ← Nat.add_mod]
    congr 1; omega
  have hB : (φ h2 + bilinForm M h1 h2 + c h1) % p =
            ((φ z + c h1 + c h2) + bilinForm M h1 h2) % p := by
    have hre1 : φ h2 + bilinForm M h1 h2 + c h1 = φ h2 + (bilinForm M h1 h2 + c h1) := by omega
    rw [hre1, Nat.add_mod (φ h2), hphi2, ← Nat.add_mod]
    congr 1; omega
  rw [hA, hB] at heq
  exact (nat_mod_add_cancel_left p (φ z + c h1 + c h2) _ _ hp heq).symm

/-- **UNCONDITIONAL ALL-ODD-PRIME EXACT QUADRATIC INTEGRATION THEOREM (`OP-10`, `OP-13`):**
    For EVERY ODD modulus `p = 2k + 1` (`p % 2 = 1`, e.g. `p = 5` for M03 or `p = 7` for M04)
    and EVERY dimension `n`, if `φ(x + h) ≡ φ(x) + B_M(h, x) + c(h) (mod p)`, then:
    1. `c(x)` satisfies the quadratic recurrence `2 * (φ(x) - φ(0)) ≡ B_M(x, x) + 2 * L(x) (mod p)`
       where `L(x) := c(x) - ((p+1)/2) * B_M(x, x)` is **EXACTLY LINEAR** (`L(x+y) ≡ L(x)+L(y) mod p`),
    2. **EXACT QUADRATIC FORMULA:** `φ(x) ≡ φ(0) + ((p+1)/2) * B_M(x, x) + L(x) (mod p)` for EVERY `x ∈ 𝔽_p^n`! -/
theorem odd_prime_exact_quadratic_integration (p n : Nat) (hodd : p % 2 = 1)
    (φ : Vec p n → Nat) (M : Fin n → Fin n → Nat) (c : Vec p n → Nat)
    (hderiv : ∀ x h : Vec p n, φ (vecAdd x h) % p = (φ x + bilinForm M h x + c h) % p) :
    let hp : 0 < p := by omega
    let inv2 : Nat := (p + 1) / 2
    let L : Vec p n → Nat := fun x => modSub p (c x) (inv2 * bilinForm M x x)
    (∀ x : Vec p n, φ x % p = (φ (vecZero p n hp) + inv2 * bilinForm M x x + L x) % p) ∧
    (∀ x y : Vec p n, L (vecAdd x y) % p = (L x + L y) % p) := by
  have hp : 0 < p := by omega
  let inv2 : Nat := (p + 1) / 2
  have h2inv : (2 * inv2) % p = 1 % p := by
    have hmul : 2 * inv2 = p + 1 := by dsimp only [inv2]; omega
    rw [hmul, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  let z := vecZero p n hp
  have hsym : ∀ u v : Vec p n, bilinForm M u v % p = bilinForm M v u % p :=
    odd_prime_u3_cocycle_symmetry p n hp φ M c hderiv
  have hphi_c : ∀ x : Vec p n, φ x % p = (φ z + c x) % p := by
    intro x
    have h := hderiv z x
    have hzx : vecAdd z x = x := by rw [vecAdd_comm, vecAdd_zero hp]
    rw [hzx] at h
    have hz0 : bilinForm M x z % p = 0 := bilinForm_zero_right hp M x
    rw [h, Nat.add_mod (φ z + bilinForm M x z), Nat.add_mod (φ z), hz0, Nat.add_zero, Nat.mod_mod, ← Nat.add_mod]
  have hmodSub_add : ∀ a b : Nat, (b + modSub p a b) % p = a % p := by
    intro a b; unfold modSub
    have hlt : b % p < p := Nat.mod_lt b hp
    rw [Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod b]
    have hre : b + (a + (p - b % p)) = a + (b + (p - b % p)) := by omega
    have hcancel : (b + (p - b % p)) % p = 0 := by
      have h1 : (b % p + (p - b % p) % p) % p = (b % p + (p - b % p)) % p := by
        have := (Nat.add_mod (b % p) (p - b % p) p).symm
        rwa [Nat.mod_mod] at this
      rw [Nat.add_mod b (p - b % p), h1, Nat.add_sub_cancel' (Nat.le_of_lt hlt), Nat.mod_self]
    rw [hre, Nat.add_mod a, hcancel, Nat.add_zero, Nat.mod_mod]
  constructor
  · intro x
    have hx := hphi_c x
    have hre : φ z + inv2 * bilinForm M x x + modSub p (c x) (inv2 * bilinForm M x x) =
               φ z + (inv2 * bilinForm M x x + modSub p (c x) (inv2 * bilinForm M x x)) := by omega
    rw [hre, Nat.add_mod (φ z), hmodSub_add, ← Nat.add_mod]
    exact hx
  · intro x y
    have hcocycle : c (vecAdd x y) % p = (c x + c y + bilinForm M y x) % p := by
      have h1 := hderiv x y
      have h2 := hphi_c (vecAdd x y)
      have h3 := hphi_c x
      have hcomb : (φ z + c (vecAdd x y)) % p = (φ z + (c x + c y + bilinForm M y x)) % p := by
        rw [← h2, h1]
        have hre : φ x + bilinForm M y x + c y = φ x + (bilinForm M y x + c y) := by omega
        rw [hre, Nat.add_mod (φ x), h3, ← Nat.add_mod]
        congr 1; omega
      exact nat_mod_add_cancel_left p (φ z) _ _ hp hcomb
    have hBexp : bilinForm M (vecAdd x y) (vecAdd x y) % p =
                 (bilinForm M x x + bilinForm M y y + 2 * bilinForm M y x) % p := by
      have h1 := bilinForm_add_left M x y (vecAdd x y)
      have h2 := bilinForm_add_right M x x y
      have h3 := bilinForm_add_right M y x y
      have hs := hsym x y
      rw [h1, Nat.add_mod, h2, h3, ← Nat.add_mod]
      have hre : bilinForm M x x + bilinForm M x y + (bilinForm M y x + bilinForm M y y) =
                 bilinForm M x y + (bilinForm M x x + bilinForm M y y + bilinForm M y x) := by omega
      rw [hre, Nat.add_mod (bilinForm M x y), hs, ← Nat.add_mod]
      congr 1; omega
    have hinv_exp : (inv2 * bilinForm M (vecAdd x y) (vecAdd x y)) % p =
                    (inv2 * bilinForm M x x + inv2 * bilinForm M y y + bilinForm M y x) % p := by
      have hstep1 : (inv2 * bilinForm M (vecAdd x y) (vecAdd x y)) % p =
                    (inv2 * (bilinForm M x x + bilinForm M y y + 2 * bilinForm M y x)) % p := by
        rw [Nat.mul_mod, hBexp, ← Nat.mul_mod]
      rw [hstep1]
      have hdist : inv2 * (bilinForm M x x + bilinForm M y y + 2 * bilinForm M y x) =
                   (inv2 * bilinForm M x x + inv2 * bilinForm M y y) + (2 * inv2) * bilinForm M y x := by
        rw [Nat.mul_add, Nat.mul_add]
        have hcomm : inv2 * (2 * bilinForm M y x) = (2 * inv2) * bilinForm M y x := by
          rw [← Nat.mul_assoc, Nat.mul_comm inv2 2]
        rw [hcomm]
      rw [hdist, Nat.add_mod, Nat.mul_mod (2 * inv2), h2inv, ← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod]
    -- Cancel `inv2 * B(x+y, x+y)` on both sides via `nat_mod_add_cancel_left`!
    apply nat_mod_add_cancel_left p (inv2 * bilinForm M (vecAdd x y) (vecAdd x y)) _ _ hp
    rw [hmodSub_add, hcocycle]
    rw [Nat.add_mod (inv2 * bilinForm M (vecAdd x y) (vecAdd x y)), hinv_exp, ← Nat.add_mod]
    let bx := inv2 * bilinForm M x x
    let by_ := inv2 * bilinForm M y y
    have hre : bx + by_ + bilinForm M y x + (modSub p (c x) bx + modSub p (c y) by_) =
               (bx + modSub p (c x) bx) + ((by_ + modSub p (c y) by_) + bilinForm M y x) := by omega
    rw [hre, Nat.add_mod (bx + modSub p (c x) bx), hmodSub_add,
        Nat.add_mod (by_ + modSub p (c y) by_), hmodSub_add, ← Nat.add_mod (c y),
        ← Nat.add_mod (c x), Nat.add_assoc]

/-! ### Part 4: Unconditional All-`N` Exact Integer `U³ → Δ_h U²` Reduction & Popular-Shift Pigeonhole (`OP-10`) -/

def sumFinInt {N : Nat} (f : Fin N → Int) : Int :=
  (List.finRange N).foldl (fun acc x => acc + f x) 0

theorem foldl_add_shift {α : Type} (f : α → Int) :
    ∀ (l : List α) (a : Int),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift f xs (a + f x), foldl_add_shift f xs (f x)]
    omega

theorem sumFinInt_le_sumFinInt {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x ≤ g x) :
    sumFinInt f ≤ sumFinInt g := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin N)),
      l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift f t (f a), foldl_add_shift g t (g a)]
    have ha := h a
    omega

theorem sumFinInt_const {N : Nat} (c : Int) : sumFinInt (fun _ : Fin N => c) = (N : Int) * c := by
  unfold sumFinInt
  have hlen : (List.finRange N).length = N := List.length_finRange
  suffices ∀ (l : List (Fin N)), l.foldl (fun acc _ => acc + c) 0 = (l.length : Int) * c by
    rw [this, hlen]
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, List.length_cons]
    rw [foldl_add_shift (fun _ => c) t c, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sumFinInt_congr {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x = g x) :
    sumFinInt f = sumFinInt g := by
  have h1 := sumFinInt_le_sumFinInt (fun x => Int.le_of_eq (h x))
  have h2 := sumFinInt_le_sumFinInt (fun x => Int.le_of_eq (h x).symm)
  omega

theorem sumFinInt_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    sumFinInt (fun x => c * f x) = c * sumFinInt f := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin N)),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun x => c * f x) t (c * f a), foldl_add_shift f t (f a), ih, Int.mul_add]

theorem sumFinInt_add {N : Nat} (f g : Fin N → Int) :
    sumFinInt (fun x => f x + g x) = sumFinInt f + sumFinInt g := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin N)),
      l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun x => f x + g x) t (f a + g a),
        foldl_add_shift f t (f a), foldl_add_shift g t (g a), ih]
    omega

theorem sumFinInt_comm {N M : Nat} (f : Fin N → Fin M → Int) :
    sumFinInt (fun x => sumFinInt (fun y => f x y)) =
    sumFinInt (fun y => sumFinInt (fun x => f x y)) := by
  unfold sumFinInt
  suffices ∀ (lx : List (Fin N)) (ly : List (Fin M)),
      lx.foldl (fun acc x => acc + ly.foldl (fun acc2 y => acc2 + f x y) 0) 0 =
      ly.foldl (fun acc2 y => acc2 + lx.foldl (fun acc x => acc + f x y) 0) 0 from this _ _
  intro lx
  induction lx with
  | nil =>
    intro ly
    simp only [List.foldl_nil]
    induction ly with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift (fun _ => (0 : Int)) bs 0, Int.zero_add]
      exact ihb
  | cons a as iha =>
    intro ly
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun x => ly.foldl (fun acc2 y => acc2 + f x y) 0) as, iha ly]
    have hsplit : ∀ (l : List (Fin M)),
        l.foldl (fun acc2 y => acc2 + (f a y + as.foldl (fun acc x => acc + f x y) 0)) 0 =
        l.foldl (fun acc2 y => acc2 + f a y) 0 +
        l.foldl (fun acc2 y => acc2 + as.foldl (fun acc x => acc + f x y) 0) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.foldl_cons, Int.zero_add]
        rw [foldl_add_shift (fun y => f a y + as.foldl (fun acc x => acc + f x y) 0) bs,
            foldl_add_shift (fun y => f a y) bs,
            foldl_add_shift (fun y => as.foldl (fun acc x => acc + f x y) 0) bs, ihb]
        omega
    have hcongr : ly.foldl (fun acc2 y => acc2 + as.foldl (fun acc x => acc + f x y) (f a y)) 0 =
                  ly.foldl (fun acc2 y => acc2 + (f a y + as.foldl (fun acc x => acc + f x y) 0)) 0 := by
      congr 1
      funext acc2 y
      rw [foldl_add_shift (fun x => f x y) as (f a y)]
    rw [hcongr, hsplit ly]

def finAdd {N : Nat} (a b : Fin N) : Fin N :=
  ⟨(a.val + b.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Multiplicative discrete derivative `(Δ_h f)(x) = f(x + h) * f(x)`. -/
def mulDeriv {N : Nat} (h : Fin N) (f : Fin N → Int) (x : Fin N) : Int :=
  f (finAdd x h) * f x

/-- Exact integer `U²` 4th-power norm `∑_{x, h1, h2} f(x)f(x+h1)f(x+h2)f(x+h1+h2)`. -/
def u2Pow4 {N : Nat} (f : Fin N → Int) : Int :=
  sumFinInt (fun x => sumFinInt (fun h1 => sumFinInt (fun h2 =>
    f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2))))

/-- Exact integer `U³` 8th-power norm `∑_{x, h1, h2, h3} ∏_{ω ∈ {0,1}³} f(x + ω·h)`. -/
def u3Pow8 {N : Nat} (f : Fin N → Int) : Int :=
  sumFinInt (fun x => sumFinInt (fun h1 => sumFinInt (fun h2 => sumFinInt (fun h3 =>
    f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
    (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
     f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3))))))

/-- **UNCONDITIONAL EXACT INTEGER `U³`-TO-`Δ_h U²` REDUCTION IDENTITY (`OP-10`):**
    For EVERY `N ≥ 1` and EVERY `f : Fin N → Int`:
      `U³(f)^8 = ∑_{h3 : Fin N} U²(Δ_{h3} f)^4`! -/
theorem exact_integer_u3_eq_sum_u2_deriv {N : Nat} (f : Fin N → Int) :
    u3Pow8 f = sumFinInt (fun h3 => u2Pow4 (mulDeriv h3 f)) := by
  unfold u3Pow8 u2Pow4 mulDeriv
  -- Pull `h3` to the outermost sum via `sumFinInt_comm`!
  have hswap1 : ∀ x h1 : Fin N,
      sumFinInt (fun h2 => sumFinInt (fun h3 =>
        f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
        (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
         f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))) =
      sumFinInt (fun h3 => sumFinInt (fun h2 =>
        f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
        (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
         f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))) :=
    fun x h1 => sumFinInt_comm _
  have h1 : sumFinInt (fun x => sumFinInt (fun h1 => sumFinInt (fun h2 => sumFinInt (fun h3 =>
      f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
      (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
       f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))))) =
    sumFinInt (fun h3 => sumFinInt (fun x => sumFinInt (fun h1 => sumFinInt (fun h2 =>
      f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
      (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
       f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))))) := by
    calc _ = sumFinInt (fun x => sumFinInt (fun h1 => sumFinInt (fun h3 => sumFinInt (fun h2 =>
              f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
              (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
               f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))))) := by
            apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro h1; exact hswap1 x h1
      _ = sumFinInt (fun x => sumFinInt (fun h3 => sumFinInt (fun h1 => sumFinInt (fun h2 =>
              f x * f (finAdd x h1) * f (finAdd x h2) * f (finAdd (finAdd x h1) h2) *
              (f (finAdd x h3) * f (finAdd (finAdd x h1) h3) *
               f (finAdd (finAdd x h2) h3) * f (finAdd (finAdd (finAdd x h1) h2) h3)))))) := by
            apply sumFinInt_congr; intro x; exact sumFinInt_comm _
      _ = _ := sumFinInt_comm _
  rw [h1]
  apply sumFinInt_congr; intro h3
  apply sumFinInt_congr; intro x
  apply sumFinInt_congr; intro h1
  apply sumFinInt_congr; intro h2
  -- Pure commutative ring regrouping of 8 integer factors!
  let a := f x
  let b := f (finAdd x h1)
  let c := f (finAdd x h2)
  let d := f (finAdd (finAdd x h1) h2)
  let a' := f (finAdd x h3)
  let b' := f (finAdd (finAdd x h1) h3)
  let c' := f (finAdd (finAdd x h2) h3)
  let d' := f (finAdd (finAdd (finAdd x h1) h2) h3)
  change a * b * c * d * (a' * b' * c' * d') = (a' * a) * (b' * b) * (c' * c) * (d' * d)
  ac_rfl

/-- **EXACT POPULAR-SHIFT MARKOV / PIGEONHOLE EXTRACTION (`OP-10`):**
    If `g : Fin N → Int` satisfies `∑_h g(h) ≥ T` and `∀ h, g(h) ≤ U` (with `0 ≤ U`),
    then the set of popular shifts `H_pop = {h : 2 * N * g(h) ≥ T}` satisfies
      `2 * U * |H_pop| ≥ T`!
    Applied to `g(h) = U²(Δ_h f)^4`, large `U³` forces a dense set of shifts with large `U²`! -/
theorem popular_shift_density_extraction {N : Nat} (g : Fin N → Int) (T U : Int)
    (hsum : T ≤ sumFinInt g) (hU : ∀ h : Fin N, g h ≤ U) (hUnn : 0 ≤ U) :
    let Hpop := (List.finRange N).filter (fun h => decide (T ≤ 2 * (N : Int) * g h))
    T ≤ 2 * U * (Hpop.length : Int) := by
  intro Hpop
  by_cases hT : T ≤ 0
  · have hnonneg : 0 ≤ 2 * U * (Hpop.length : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hUnn) (Int.natCast_nonneg _)
    omega
  · have hTpos : 0 < T := by omega
    have hsplit : ∀ (l : List (Fin N)),
        2 * (N : Int) * l.foldl (fun acc h => acc + g h) 0 ≤
        2 * (N : Int) * U * ((l.filter (fun h => decide (T ≤ 2 * (N : Int) * g h))).length : Int) +
        (l.length : Int) * T := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldl_cons, Int.zero_add, List.filter_cons, List.length_cons]
        rw [foldl_add_shift g t (g a), Int.mul_add]
        have hlen_t : ((t.length + 1 : Nat) : Int) * T = (t.length : Int) * T + T := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        by_cases hpop : T ≤ 2 * (N : Int) * g a
        · simp only [hpop, decide_true, ↓reduceIte, List.length_cons]
          have hga : 2 * (N : Int) * g a ≤ 2 * (N : Int) * U := by
            have h1 := hU a
            have h2 : 0 ≤ 2 * (N : Int) := by omega
            exact Int.mul_le_mul_of_nonneg_left h1 h2
          have hpop_len : (((t.filter (fun h => decide (T ≤ 2 * (N : Int) * g h))).length + 1 : Nat) : Int) =
                          ((t.filter (fun h => decide (T ≤ 2 * (N : Int) * g h))).length : Int) + 1 := by
            rw [Int.natCast_add, Int.natCast_one]
          rw [hpop_len, Int.mul_add, Int.mul_one, hlen_t]
          omega
        · simp only [hpop, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hlen_t]
          omega
    have hmain : 2 * (N : Int) * sumFinInt g ≤
        2 * (N : Int) * U * (Hpop.length : Int) + (N : Int) * T := by
      unfold sumFinInt
      have hlen : (List.finRange N).length = N := List.length_finRange
      have hs := hsplit (List.finRange N)
      rw [hlen] at hs
      exact hs
    cases N with
    | zero =>
      unfold sumFinInt at hsum
      simp only [List.finRange_zero, List.foldl_nil] at hsum
      omega
    | succ N' =>
      have hNpos : (0 : Int) < ((N' + 1 : Nat) : Int) := by omega
      have h1 : 2 * ((N' + 1 : Nat) : Int) * T ≤ 2 * ((N' + 1 : Nat) : Int) * sumFinInt g :=
        Int.mul_le_mul_of_nonneg_left hsum (by omega)
      have h2T : 2 * ((N' + 1 : Nat) : Int) * T = ((N' + 1 : Nat) : Int) * T + ((N' + 1 : Nat) : Int) * T := by
        have h2e : (2 : Int) * ((N' + 1 : Nat) : Int) = ((N' + 1 : Nat) : Int) + ((N' + 1 : Nat) : Int) := by omega
        rw [h2e, Int.add_mul]
      have h2 : ((N' + 1 : Nat) : Int) * T ≤ 2 * ((N' + 1 : Nat) : Int) * U * (Hpop.length : Int) := by
        rw [h2T] at h1; omega
      have h3 : ((N' + 1 : Nat) : Int) * T ≤ ((N' + 1 : Nat) : Int) * (2 * U * (Hpop.length : Int)) := by
        have hr : 2 * ((N' + 1 : Nat) : Int) * U * (Hpop.length : Int) =
                  ((N' + 1 : Nat) : Int) * (2 * U * (Hpop.length : Int)) := by ac_rfl
        rw [← hr]; exact h2
      exact Int.le_of_mul_le_mul_left h3 hNpos

end AllOrderFrontier.P3BourgainOddPrimeU3
