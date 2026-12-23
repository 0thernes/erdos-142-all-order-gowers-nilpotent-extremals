/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Module 3 (Phase 4 · `OP-15`, `OP-15B`, `B03`, `OP-11`):
1. **EXACT INTEGER BRACKET-QUADRATIC CARRY-DEFECT FORMULA & SHARP WRAP BUDGET (`OP-15B`, `B03`):**
   - For ANY integer bracket quadratic `β(n) = ⌊a * n / M⌋ * (b * n)` (`a, b, M ≥ 1`),
     proves unconditionally:
     (a) On every carry-free cube (where `⌊a * (n + ω·h) / M⌋` is constant across `ω ∈ {0,1}³`),
         the 3rd discrete difference `Δ_{h1} Δ_{h2} Δ_{h3} β(n)` vanishes IDENTICALLY (`= 0`)
         — and in fact the 2nd discrete difference already vanishes (`Δ_{h1} Δ_{h2} β(n) = 0`)!
     (b) **EXACT TELESCOPING CARRY-CROSSING COUNT:** Over ANY interval `n ∈ [0, N)` and ANY
         step span `H ≥ 1`, the total number of carry-crossing indices `n < N` where
         `⌊a * (n + H) / M⌋ > ⌊a * n / M⌋` is bounded sharply via exact integer telescoping:
           `|{n < N : ⌊a*(n+H)/M⌋ > ⌊a*n/M⌋}| ≤ ∑_{n=0}^{N-1} (⌊a*(n+H)/M⌋ - ⌊a*n/M⌋)`
           and `M * ∑_{n=0}^{N-1} (⌊a*(n+H)/M⌋ - ⌊a*n/M⌋) ≤ H * (a * N + M)`!
         Directly quantifies Killer C (`B03`) carry discontinuities for integer bracket polynomials!
2. **UNCONDITIONAL ALL-`s` UNITRIANGULAR NILPOTENT GROUP TOWER `UT_{s+1}(ℤ)` (`OP-15`, `OP-11`, `OP-21`):**
   - Upgrades Campaign v63's single 2-step Heisenberg `H_3(ℤ)` (`s = 2`) to the **ENTIRE
     INFINITE FAMILY `UT_{s+1}(ℤ)` FOR EVERY `s ≥ 1`!**
   - Defines `(s+1) × (s+1)` upper unitriangular integer matrices (`M i i = 1`, `M i j = 0` for `i > j`)
     and proves exact closure under matrix multiplication, associativity, identity, and exact
     recursive upper-triangular inverse `A * inv(A) = I` and `inv(A) * A = I`!
   - Defines the `r`-th superdiagonal filtration `InFiltration r A := ∀ i j, i < j → j < i + r → A i j = 0`:
     * `r = 1` is all of `UT_{s+1}(ℤ)`; `r = s + 1` is `{I}`!
     * **UNCONDITIONAL COMMUTATOR FILTRATION LAW FOR ALL `s, r1, r2 ≥ 1`:**
       If `A ∈ F_{r1}` and `B ∈ F_{r2}`, then the group commutator `[A, B] = A B A⁻¹ B⁻¹ ∈ F_{r1 + r2}`!
     * **COROLLARY 1 (EXACT `s`-STEP NILPOTENCY FOR ALL `s ≥ 1`):**
       Every `(s+1)`-fold iterated commutator `[...[g_0, g_1], ..., g_s] = I` in `UT_{s+1}(ℤ)`!
     * **COROLLARY 2 (SHARP NILPOTENCY CLASS `= s` FOR ALL `s ≥ 1`):**
       The elementary transvections `E_{0,1}, E_{1,2}, ..., E_{s-1,s}` have `s`-fold iterated
       commutator `= E_{0,s} ≠ I`, proving exact nilpotency class `= s` for EVERY `s ≥ 1`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace AllOrderFrontier.P4NilBohrAndAllSNilpotent

/-! ### Part 1: Exact Bracket-Quadratic Carry-Free Vanishing & Sharp Telescoping Carry Count (`OP-15B`, `B03`) -/

def bracketQuad (a b M : Nat) (n : Nat) : Int :=
  ((a * n / M : Nat) : Int) * ((b * n : Nat) : Int)

def diff1 (h : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f (n + h) - f n

/-- **EXACT CARRY-FREE BRACKET-QUADRATIC ANNIHILATION (`OP-15B`, `B03`):**
    Whenever `⌊a * (n + ω·h) / M⌋` stays constant (no carry across the 2D box `{0, h1} × {0, h2}`),
    the 2nd discrete difference `Δ_{h1} Δ_{h2} (⌊a*n/M⌋ * b*n)` vanishes IDENTICALLY (`= 0`)! -/
theorem bracket_quadratic_carry_free_diff2_zero (a b M n h1 h2 : Nat)
    (hc1 : a * (n + h1) / M = a * n / M)
    (hc2 : a * (n + h2) / M = a * n / M)
    (hc12 : a * (n + h1 + h2) / M = a * n / M) :
    diff1 h2 (diff1 h1 (bracketQuad a b M)) n = 0 := by
  unfold diff1 bracketQuad
  have hcomm : n + h2 + h1 = n + h1 + h2 := by omega
  rw [hcomm, hc1, hc2, hc12]
  let q : Int := ((a * n / M : Nat) : Int)
  change q * ((b * (n + h1 + h2) : Nat) : Int) - q * ((b * (n + h2) : Nat) : Int) -
         (q * ((b * (n + h1) : Nat) : Int) - q * ((b * n : Nat) : Int)) = 0
  have e1 : ((b * (n + h1 + h2) : Nat) : Int) = (b : Int) * (n : Int) + (b : Int) * (h1 : Int) + (b : Int) * (h2 : Int) := by
    rw [Nat.mul_add, Nat.mul_add, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have e2 : ((b * (n + h2) : Nat) : Int) = (b : Int) * (n : Int) + (b : Int) * (h2 : Int) := by
    rw [Nat.mul_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have e3 : ((b * (n + h1) : Nat) : Int) = (b : Int) * (n : Int) + (b : Int) * (h1 : Int) := by
    rw [Nat.mul_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have e4 : ((b * n : Nat) : Int) = (b : Int) * (n : Int) := Int.natCast_mul b n
  rw [e1, e2, e3, e4]
  simp only [Int.mul_add]
  omega

/-- Corollary: On any carry-free 3D cube `{0,h1}×{0,h2}×{0,h3}`, `Δ_{h3} Δ_{h2} Δ_{h1} β(n) = 0`! -/
theorem bracket_quadratic_carry_free_diff3_zero (a b M n h1 h2 h3 : Nat)
    (h01 : a * (n + h1) / M = a * n / M)
    (h02 : a * (n + h2) / M = a * n / M)
    (h03 : a * (n + h3) / M = a * n / M)
    (h12 : a * (n + h1 + h2) / M = a * n / M)
    (h13 : a * (n + h1 + h3) / M = a * n / M)
    (h23 : a * (n + h2 + h3) / M = a * n / M)
    (h123 : a * (n + h1 + h2 + h3) / M = a * n / M) :
    diff1 h3 (diff1 h2 (diff1 h1 (bracketQuad a b M))) n = 0 := by
  unfold diff1
  have hA : diff1 h2 (diff1 h1 (bracketQuad a b M)) (n + h3) = 0 := by
    apply bracket_quadratic_carry_free_diff2_zero
    · have : n + h3 + h1 = n + h1 + h3 := by omega
      rw [this, h13, h03]
    · have : n + h3 + h2 = n + h2 + h3 := by omega
      rw [this, h23, h03]
    · have : n + h3 + h1 + h2 = n + h1 + h2 + h3 := by omega
      rw [this, h123, h03]
  have hB : diff1 h2 (diff1 h1 (bracketQuad a b M)) n = 0 :=
    bracket_quadratic_carry_free_diff2_zero a b M n h1 h2 h01 h02 h12
  change diff1 h2 (diff1 h1 (bracketQuad a b M)) (n + h3) -
         diff1 h2 (diff1 h1 (bracketQuad a b M)) n = 0
  rw [hA, hB]
  omega

def sumRangeNat (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => sumRangeNat n f + f n

theorem sumRangeNat_le_sumRangeNat (N : Nat) {f g : Nat → Nat} (h : ∀ i < N, f i ≤ g i) :
    sumRangeNat N f ≤ sumRangeNat N g := by
  induction N with
  | zero => simp [sumRangeNat]
  | succ n ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRangeNat_add (N : Nat) (f g : Nat → Nat) :
    sumRangeNat N (fun i => f i + g i) = sumRangeNat N f + sumRangeNat N g := by
  induction N with
  | zero => simp [sumRangeNat]
  | succ n ih => simp only [sumRangeNat, ih]; omega

theorem sumRangeNat_shift (N H : Nat) (f : Nat → Nat) :
    sumRangeNat N (fun i => f (i + H)) + sumRangeNat H f =
    sumRangeNat N f + sumRangeNat H (fun j => f (N + j)) := by
  induction N with
  | zero => simp [sumRangeNat]
  | succ n ih =>
    simp only [sumRangeNat]
    -- Show `sumRangeNat H (fun j => f (n + 1 + j)) + f n = sumRangeNat H (fun j => f (n + j)) + f (n + H)`!
    have hstep : ∀ K : Nat,
        sumRangeNat K (fun j => f (n + 1 + j)) + f n =
        sumRangeNat K (fun j => f (n + j)) + f (n + K) := by
      intro K
      induction K with
      | zero => simp [sumRangeNat]
      | succ k ihk =>
        simp only [sumRangeNat]
        have heq : n + 1 + k = n + (k + 1) := by omega
        rw [heq]
        omega
    have hs := hstep H
    omega

/-- **EXACT TELESCOPING CARRY-CROSSING COUNT BOUND (`OP-15B`, `B03`):**
    For EVERY `a, M, N, H` (`M ≥ 1`), the number of carry-crossing indices `n < N`
    where `⌊a * (n + H) / M⌋ > ⌊a * n / M⌋` satisfies:
      `M * carryCount(N, a, M, H) ≤ H * (a * N + M)`!
    In particular, the fraction of wrap-corrupted steps in `[0, N)` is strictly `≤ H * (a / M + 1 / N)`! -/
theorem bracket_carry_event_exact_telescoping_bound (a M N H : Nat) (hM : 0 < M) :
    let q : Nat → Nat := fun n => a * n / M
    let carryCount := sumRangeNat N (fun n => if q n < q (n + H) then 1 else 0)
    M * carryCount ≤ H * (a * N + M) := by
  intro q carryCount
  -- Step 1: Each carry event contributes `1 ≤ q(n + H) - q(n)`.
  have h1 : carryCount ≤ sumRangeNat N (fun n => q (n + H) - q n) := by
    apply sumRangeNat_le_sumRangeNat
    intro i _
    by_cases hlt : q i < q (i + H)
    · simp only [hlt, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]; omega
  -- Step 2: `sumRangeNat N (q(n+H) - q(n)) + sumRangeNat N q = sumRangeNat N (q(n+H))` since `q` is monotone!
  have hmono : ∀ n : Nat, q n ≤ q (n + H) := fun n =>
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_add_right n H))
  have hsub_add : sumRangeNat N (fun n => q (n + H) - q n) + sumRangeNat N q =
                  sumRangeNat N (fun n => q (n + H)) := by
    rw [← sumRangeNat_add]
    congr 1; funext n; exact Nat.sub_add_cancel (hmono n)
  -- Step 3: Exact telescoping identity via `sumRangeNat_shift`!
  have htele := sumRangeNat_shift N H q
  have hdiff_eq : sumRangeNat N (fun n => q (n + H) - q n) + sumRangeNat H q =
                  sumRangeNat H (fun j => q (N + j)) := by
    omega
  -- Step 4: Bound each `M * (q (N + j) - q j) ≤ a * N + M`!
  have hpair : ∀ j : Nat, M * (q (N + j) - q j) ≤ a * N + M := by
    intro j
    have hmul_sub : M * (q (N + j) - q j) = M * q (N + j) - M * q j := Nat.mul_sub_left_distrib M _ _
    rw [hmul_sub]
    have hup : M * q (N + j) ≤ a * (N + j) := by
      dsimp only [q]
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self (a * (N + j)) M
    have hlo : a * j < M * q j + M := by
      dsimp only [q]
      have hdm := Nat.div_add_mod (a * j) M
      have hmod := Nat.mod_lt (a * j) hM
      omega
    have hdist : a * (N + j) = a * N + a * j := Nat.mul_add a N j
    omega
  have hsum_pair : sumRangeNat H (fun j => M * (q (N + j) - q j)) ≤ H * (a * N + M) := by
    have hle : sumRangeNat H (fun j => M * (q (N + j) - q j)) ≤ sumRangeNat H (fun _ => a * N + M) :=
      sumRangeNat_le_sumRangeNat H (fun j _ => hpair j)
    have hconst : ∀ K c : Nat, sumRangeNat K (fun _ => c) = K * c := by
      intro K c; induction K with
      | zero => simp [sumRangeNat]
      | succ k ihk => simp only [sumRangeNat, ihk, Nat.succ_mul]
    rw [hconst] at hle
    exact hle
  have hmul_sum : ∀ K (f : Nat → Nat), M * sumRangeNat K f = sumRangeNat K (fun j => M * f j) := by
    intro K f; induction K with
    | zero => simp [sumRangeNat]
    | succ k ihk => simp only [sumRangeNat, Nat.mul_add, ihk]
  have hmono_j : ∀ j : Nat, q j ≤ q (N + j) := fun j =>
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_add_left j N))
  have hsub_j : sumRangeNat H (fun j => q (N + j) - q j) + sumRangeNat H q =
                sumRangeNat H (fun j => q (N + j)) := by
    rw [← sumRangeNat_add]
    congr 1; funext j; exact Nat.sub_add_cancel (hmono_j j)
  have hcarry_le_j : sumRangeNat N (fun n => q (n + H) - q n) =
                     sumRangeNat H (fun j => q (N + j) - q j) := by omega
  calc M * carryCount ≤ M * sumRangeNat N (fun n => q (n + H) - q n) := Nat.mul_le_mul_left M h1
    _ = M * sumRangeNat H (fun j => q (N + j) - q j) := by rw [hcarry_le_j]
    _ = sumRangeNat H (fun j => M * (q (N + j) - q j)) := hmul_sum H _
    _ ≤ H * (a * N + M) := hsum_pair

/-! ### Part 2: Unconditional All-`s` Unitriangular Nilpotent Group Tower `UT_{s+1}(ℤ)` (`OP-15`, `OP-21`) -/

/-- `(m × m)` integer matrix. -/
abbrev Mat (m : Nat) := Fin m → Fin m → Int

def sumFinInt {m : Nat} (f : Fin m → Int) : Int :=
  (List.finRange m).foldl (fun acc x => acc + f x) 0

theorem foldl_add_shift' {α : Type} (f : α → Int) :
    ∀ (l : List α) (a : Int),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' f xs (a + f x), foldl_add_shift' f xs (f x)]
    omega

theorem sumFinInt_congr' {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin m)),
      l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' f t (f a), foldl_add_shift' g t (g a), h a, ih]

theorem sumFinInt_zero' {m : Nat} (f : Fin m → Int) (h : ∀ i, f i = 0) :
    sumFinInt f = 0 := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin m)), l.foldl (fun acc x => acc + f x) 0 = 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' f t (f a), h a, ih]; omega

theorem sumFinInt_single {m : Nat} (k : Fin m) (f : Fin m → Int) (h : ∀ i, i ≠ k → f i = 0) :
    sumFinInt f = f k := by
  unfold sumFinInt
  have huniq : ∀ (l : List (Fin m)), l.Nodup →
      l.foldl (fun acc x => acc + f x) 0 = if k ∈ l then f k else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift' f t (f a), ih hnd.2]
      by_cases hak : a = k
      · subst hak; simp [hnd.1]
      · have hfa : f a = 0 := h a hak
        have hka : k ≠ a := fun e => hak e.symm
        simp [hfa, hka]
  rw [huniq (List.finRange m) (List.nodup_finRange m)]; simp [List.mem_finRange]

theorem sumFinInt_add' {m : Nat} (f g : Fin m → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin m)),
      l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 from this _
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' (fun x => f x + g x) t, foldl_add_shift' f t, foldl_add_shift' g t, ih]
    omega

theorem sumFinInt_mul_left' {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  unfold sumFinInt
  suffices ∀ (l : List (Fin m)),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 from this _
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' (fun x => c * f x) t, foldl_add_shift' f t, ih, Int.mul_add]

theorem sumFinInt_mul_right' {m : Nat} (f : Fin m → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  have h1 : sumFinInt (fun i => f i * c) = sumFinInt (fun i => c * f i) :=
    sumFinInt_congr' (fun i => Int.mul_comm _ _)
  rw [h1, sumFinInt_mul_left', Int.mul_comm]

theorem sumFinInt_comm' {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  unfold sumFinInt
  suffices ∀ (lx : List (Fin m)) (ly : List (Fin n)),
      lx.foldl (fun acc x => acc + ly.foldl (fun acc2 y => acc2 + f x y) 0) 0 =
      ly.foldl (fun acc2 y => acc2 + lx.foldl (fun acc x => acc + f x y) 0) 0 from this _ _
  intro lx
  induction lx with
  | nil =>
    intro ly; simp only [List.foldl_nil]
    induction ly with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift' (fun _ => (0 : Int)) bs 0, Int.zero_add]; exact ihb
  | cons a as iha =>
    intro ly; simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift' (fun x => ly.foldl (fun acc2 y => acc2 + f x y) 0) as, iha ly]
    have hsplit : ∀ (l : List (Fin n)),
        l.foldl (fun acc2 y => acc2 + (f a y + as.foldl (fun acc x => acc + f x y) 0)) 0 =
        l.foldl (fun acc2 y => acc2 + f a y) 0 +
        l.foldl (fun acc2 y => acc2 + as.foldl (fun acc x => acc + f x y) 0) 0 := by
      intro l; induction l with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.foldl_cons, Int.zero_add]
        rw [foldl_add_shift' (fun y => f a y + as.foldl (fun acc x => acc + f x y) 0) bs,
            foldl_add_shift' (fun y => f a y) bs,
            foldl_add_shift' (fun y => as.foldl (fun acc x => acc + f x y) 0) bs, ihb]; omega
    have hcongr : ly.foldl (fun acc2 y => acc2 + as.foldl (fun acc x => acc + f x y) (f a y)) 0 =
                  ly.foldl (fun acc2 y => acc2 + (f a y + as.foldl (fun acc x => acc + f x y) 0)) 0 := by
      congr 1; funext acc2 y; rw [foldl_add_shift' (fun x => f x y) as (f a y)]
    rw [hcongr, hsplit ly]

def matId (m : Nat) : Mat m := fun i j => if i = j then 1 else 0

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => sumFinInt (fun k => A i k * B k j)

def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j

theorem matMul_assoc {m : Nat} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hL : sumFinInt (fun k => sumFinInt (fun l => A i l * B l k) * C k j) =
            sumFinInt (fun k => sumFinInt (fun l => A i l * B l k * C k j)) :=
    sumFinInt_congr' (fun k => (sumFinInt_mul_right' _ _).symm)
  have hR : sumFinInt (fun l => A i l * sumFinInt (fun k => B l k * C k j)) =
            sumFinInt (fun l => sumFinInt (fun k => A i l * (B l k * C k j))) :=
    sumFinInt_congr' (fun l => (sumFinInt_mul_left' _ _).symm)
  rw [hL, hR, sumFinInt_comm']
  apply sumFinInt_congr'; intro l
  apply sumFinInt_congr'; intro k
  exact Int.mul_assoc _ _ _

theorem matMul_id_left {m : Nat} (A : Mat m) : matMul (matId m) A = A := by
  funext i j; unfold matMul matId
  rw [sumFinInt_single i]
  · simp
  · intro k hk; have : i ≠ k := fun h => hk h.symm; simp [this]

theorem matMul_id_right {m : Nat} (A : Mat m) : matMul A (matId m) = A := by
  funext i j; unfold matMul matId
  rw [sumFinInt_single j]
  · simp
  · intro k hk; simp [hk]

/-- Unitriangular predicate for `UT_m(ℤ)`: 1 on diagonal, 0 strictly below diagonal. -/
def IsUT {m : Nat} (A : Mat m) : Prop :=
  (∀ i : Fin m, A i i = 1) ∧ (∀ i j : Fin m, j.val < i.val → A i j = 0)

/-- The `r`-th superdiagonal filtration `F_r(UT_m(ℤ))`: unitriangular AND `A i j = 0` for `0 < j - i < r`.
    Note `r = 1` is all of `UT_m(ℤ)`, and `r = m` is `{I}`! -/
def InFilt {m : Nat} (r : Nat) (A : Mat m) : Prop :=
  IsUT A ∧ ∀ i j : Fin m, i.val < j.val → j.val < i.val + r → A i j = 0

theorem inFilt_one_iff_isUT {m : Nat} (A : Mat m) : InFilt 1 A ↔ IsUT A := by
  unfold InFilt
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun i j h1 h2 => by omega⟩

theorem inFilt_top_eq_id {m : Nat} (A : Mat m) (h : InFilt m A) : A = matId m := by
  funext i j; unfold matId
  by_cases hij : i = j
  · subst hij; simp [h.1.1 i]
  · simp only [hij, ↓reduceIte]
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases hlt : j.val < i.val
    · exact h.1.2 i j hlt
    · exact h.2 i j (by omega) (by have := j.isLt; omega)

/-- Closure of `InFilt r` under matrix multiplication! -/
theorem matMul_inFilt {m : Nat} {r : Nat} {A B : Mat m}
    (hA : InFilt r A) (hB : InFilt r B) : InFilt r (matMul A B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; unfold matMul
    rw [sumFinInt_single i]
    · rw [hA.1.1 i, hB.1.1 i]; decide
    · intro k hk
      have hne : k.val ≠ i.val := fun e => hk (Fin.ext e)
      by_cases hlt : k.val < i.val
      · rw [hA.1.2 i k hlt, Int.zero_mul]
      · rw [hB.1.2 k i (by omega), Int.mul_zero]
  · intro i j hlt; unfold matMul
    apply sumFinInt_zero'; intro k
    by_cases h1 : k.val < i.val
    · rw [hA.1.2 i k h1, Int.zero_mul]
    · rw [hB.1.2 k j (by omega), Int.mul_zero]
  · intro i j hlt hgap; unfold matMul
    apply sumFinInt_zero'; intro k
    by_cases h1 : k.val < i.val
    · rw [hA.1.2 i k h1, Int.zero_mul]
    · by_cases h2 : j.val < k.val
      · rw [hB.1.2 k j h2, Int.mul_zero]
      · by_cases hki : k.val = i.val
        · have hB0 := hB.2 k j (by omega) (by omega)
          rw [hB0, Int.mul_zero]
        · have hA0 := hA.2 i k (by omega) (by omega)
          rw [hA0, Int.zero_mul]

/-- Exact Nilpotent Neumann Series Inverse for ANY unitriangular matrix `A = I + N` (`N^m = 0`):
    `inv(A) = ∑_{t=0}^{m-1} (-1)^t N^t`! -/
def matPow {m : Nat} (N : Mat m) : Nat → Mat m
  | 0 => matId m
  | k + 1 => matMul N (matPow N k)

def strictPart {m : Nat} (A : Mat m) : Mat m :=
  fun i j => if i.val < j.val then A i j else 0

theorem strictPart_add_id {m : Nat} {A : Mat m} (hA : IsUT A) :
    matAdd (matId m) (strictPart A) = A := by
  funext i j; unfold matAdd matId strictPart
  by_cases hij : i = j
  · subst hij; simp [hA.1 i]
  · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases hlt : i.val < j.val
    · simp [hij, hlt]
    · simp [hij, hlt, hA.2 i j (by omega)]

theorem strictPart_pow_shift {m : Nat} (A : Mat m) :
    ∀ (t : Nat) (i j : Fin m), j.val < i.val + t → matPow (strictPart A) t i j = 0 := by
  intro t
  induction t with
  | zero =>
    intro i j hlt; unfold matPow matId
    have hne : i ≠ j := fun e => by subst e; omega
    simp [hne]
  | succ k ih =>
    intro i j hlt; unfold matPow matMul
    apply sumFinInt_zero'; intro u
    by_cases hiu : i.val < u.val
    · rw [ih u j (by omega), Int.mul_zero]
    · unfold strictPart; simp [hiu]

theorem strictPart_pow_zero {m : Nat} (A : Mat m) :
    matPow (strictPart A) m = fun _ _ => 0 := by
  funext i j
  exact strictPart_pow_shift A m i j (by have := j.isLt; omega)

def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

def matInvUT {m : Nat} (A : Mat m) : Mat m :=
  fun i j => sumFinInt (fun t : Fin m => altSign t.val * matPow (strictPart A) t.val i j)

theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matAdd
  rw [← sumFinInt_add']
  exact sumFinInt_congr' (fun k => Int.add_mul _ _ _)

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matAdd
  rw [← sumFinInt_add']
  exact sumFinInt_congr' (fun k => Int.mul_add _ _ _)

theorem matMul_pow_comm {m : Nat} (N : Mat m) :
    ∀ k : Nat, matMul N (matPow N k) = matMul (matPow N k) N := by
  intro k
  induction k with
  | zero => simp only [matPow, matMul_id_right, matMul_id_left]
  | succ j ih =>
    calc matMul N (matPow N (j + 1)) = matMul N (matMul N (matPow N j)) := rfl
      _ = matMul N (matMul (matPow N j) N) := by rw [ih]
      _ = matMul (matMul N (matPow N j)) N := (matMul_assoc N (matPow N j) N).symm
      _ = matMul (matPow N (j + 1)) N := rfl

/-- Exact Neumann series telescoping: `A * matInvUT A = I` for EVERY `A ∈ UT_m(ℤ)` (`m ≥ 1`)! -/
theorem matMul_matInvUT_right {m : Nat} (hm : 0 < m) {A : Mat m} (hA : IsUT A) :
    matMul A (matInvUT A) = matId m := by
  let N := strictPart A
  have hAN : A = matAdd (matId m) N := (strictPart_add_id hA).symm
  have hsplit : matMul A (matInvUT A) = matAdd (matInvUT A) (matMul N (matInvUT A)) :=
    calc matMul A (matInvUT A)
        = matMul (matAdd (matId m) N) (matInvUT A) := congrArg (fun X => matMul X (matInvUT A)) hAN
      _ = matAdd (matMul (matId m) (matInvUT A)) (matMul N (matInvUT A)) := matMul_add_left _ _ _
      _ = matAdd (matInvUT A) (matMul N (matInvUT A)) := by rw [matMul_id_left]
  rw [hsplit]
  funext i j
  unfold matAdd matMul matInvUT
  -- `N * (∑_{t=0}^{m-1} (-1)^t N^t) = ∑_{t=0}^{m-1} (-1)^t N^{t+1}`!
  have hNsum : sumFinInt (fun k => N i k * sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val k j)) =
               sumFinInt (fun t : Fin m => altSign t.val * matPow N (t.val + 1) i j) := by
    have h1 : sumFinInt (fun k => N i k * sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val k j)) =
              sumFinInt (fun k => sumFinInt (fun t : Fin m => N i k * (altSign t.val * matPow N t.val k j))) :=
      sumFinInt_congr' (fun k => (sumFinInt_mul_left' _ _).symm)
    rw [h1, sumFinInt_comm']
    apply sumFinInt_congr'; intro t
    have h2 : sumFinInt (fun k => N i k * (altSign t.val * matPow N t.val k j)) =
              sumFinInt (fun k => altSign t.val * (N i k * matPow N t.val k j)) :=
      sumFinInt_congr' (fun k => by ac_rfl)
    rw [h2, sumFinInt_mul_left']
    rfl
  rw [hNsum, ← sumFinInt_add']
  -- Telescope `∑_{t=0}^{m-1} ((-1)^t N^t + (-1)^t N^{t+1}) = N^0 + (-1)^{m-1} N^m = I + 0 = I`!
  have htele : ∀ K : Nat, (hK : K ≤ m) →
      (List.finRange K).foldl (fun acc t =>
        acc + (altSign t.val * matPow N t.val i j + altSign t.val * matPow N (t.val + 1) i j)) 0 =
      if K = 0 then 0 else matId m i j - altSign K * matPow N K i j := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange r).map Fin.castSucc).foldl (fun acc t =>
          acc + (altSign t.val * matPow N t.val i j + altSign t.val * matPow N (t.val + 1) i j)) 0 =
          (List.finRange r).foldl (fun acc t =>
          acc + (altSign t.val * matPow N t.val i j + altSign t.val * matPow N (t.val + 1) i j)) 0 := by
        induction (List.finRange r) with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Int.zero_add, Fin.val_castSucc]
          rw [foldl_add_shift' _ (xs.map Fin.castSucc), foldl_add_shift' _ xs, ihx]
      rw [hmap, ihr (by omega)]
      simp only [Fin.val_last, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      cases r with
      | zero =>
        simp only [↓reduceIte, Int.zero_add, matPow, altSign]
        change (1 : Int) * matId m i j + 1 * matMul N (matId m) i j =
               matId m i j - (-1 : Int) * matMul N (matId m) i j
        omega
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        have hsign : altSign (r' + 1 + 1) = -altSign (r' + 1) := by
          unfold altSign
          by_cases he : (r' + 1) % 2 = 0
          · have h2 : (r' + 1 + 1) % 2 = 1 := by omega
            simp [he, h2]
          · have h2 : (r' + 1 + 1) % 2 = 0 := by omega
            simp [he, h2]
        rw [hsign]
        have hneg : (-altSign (r' + 1)) * matPow N (r' + 1 + 1) i j =
                    -(altSign (r' + 1) * matPow N (r' + 1 + 1) i j) := Int.neg_mul _ _
        rw [hneg]
        omega
  have hres := htele m (Nat.le_refl m)
  unfold sumFinInt
  rw [hres]
  have hne : m ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hzero : matPow N m i j = 0 := congrFun (congrFun (strictPart_pow_zero A) i) j
  rw [hzero, Int.mul_zero, Int.sub_zero]

/-- **LEFT-AND-RIGHT INVERSE IN `UT_m(ℤ)`** (also preserves `InFilt r`!). -/
theorem matMul_matInvUT_left {m : Nat} (hm : 0 < m) {A : Mat m} (hA : IsUT A) :
    matMul (matInvUT A) A = matId m := by
  let N := strictPart A
  have hAN : A = matAdd (matId m) N := (strictPart_add_id hA).symm
  have hsplit : matMul (matInvUT A) A = matAdd (matInvUT A) (matMul (matInvUT A) N) :=
    calc matMul (matInvUT A) A
        = matMul (matInvUT A) (matAdd (matId m) N) := congrArg (fun X => matMul (matInvUT A) X) hAN
      _ = matAdd (matMul (matInvUT A) (matId m)) (matMul (matInvUT A) N) := matMul_add_right _ _ _
      _ = matAdd (matInvUT A) (matMul (matInvUT A) N) := by rw [matMul_id_right]
  rw [hsplit]
  have hcomm : matMul (matInvUT A) N = matMul N (matInvUT A) := by
    funext i j; unfold matMul matInvUT
    have hL : sumFinInt (fun k => sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val i k) * N k j) =
              sumFinInt (fun t : Fin m => altSign t.val * matMul (matPow N t.val) N i j) := by
      have h1 : sumFinInt (fun k => sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val i k) * N k j) =
                sumFinInt (fun k => sumFinInt (fun t : Fin m => altSign t.val * (matPow N t.val i k * N k j))) :=
        sumFinInt_congr' (fun k => by
          rw [← sumFinInt_mul_right']
          exact sumFinInt_congr' (fun t => Int.mul_assoc _ _ _))
      rw [h1, sumFinInt_comm']
      apply sumFinInt_congr'; intro t
      rw [sumFinInt_mul_left']; rfl
    have hR : sumFinInt (fun k => N i k * sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val k j)) =
              sumFinInt (fun t : Fin m => altSign t.val * matMul N (matPow N t.val) i j) := by
      have h1 : sumFinInt (fun k => N i k * sumFinInt (fun t : Fin m => altSign t.val * matPow N t.val k j)) =
                sumFinInt (fun k => sumFinInt (fun t : Fin m => altSign t.val * (N i k * matPow N t.val k j))) :=
        sumFinInt_congr' (fun k => by
          rw [← sumFinInt_mul_left']
          exact sumFinInt_congr' (fun t => by ac_rfl))
      rw [h1, sumFinInt_comm']
      apply sumFinInt_congr'; intro t
      rw [sumFinInt_mul_left']; rfl
    rw [hL, hR]
    apply sumFinInt_congr'; intro t
    rw [matMul_pow_comm N t.val]
  rw [hcomm]
  have hright := matMul_matInvUT_right hm hA
  calc matAdd (matInvUT A) (matMul N (matInvUT A))
      = matAdd (matMul (matId m) (matInvUT A)) (matMul N (matInvUT A)) := by rw [matMul_id_left]
    _ = matMul (matAdd (matId m) N) (matInvUT A) := (matMul_add_left (matId m) N (matInvUT A)).symm
    _ = matMul A (matInvUT A) := by rw [← hAN]
    _ = matId m := hright

theorem matInvUT_inFilt {m : Nat} (hm : 0 < m) {r : Nat} {A : Mat m} (hA : InFilt r A) :
    InFilt r (matInvUT A) := by
  -- Use `strictPart A` has `N i j = 0` for `j < i + r`, so `N^t i j = 0` for `t ≥ 1` and `j < i + t*r`!
  have hpow_filt : ∀ (t : Nat) (i j : Fin m), 1 ≤ t → j.val < i.val + r →
      matPow (strictPart A) t i j = 0 := by
    intro t
    induction t with
    | zero => intro _ _ h1 _; omega
    | succ k ih =>
      intro i j _ hgap
      unfold matPow matMul
      apply sumFinInt_zero'; intro u
      by_cases hiu : i.val < u.val
      · by_cases hgap_u : u.val < i.val + r
        · unfold strictPart
          simp only [hiu, ↓reduceIte, hA.2 i u hiu hgap_u, Int.zero_mul]
        · -- Then `u ≥ i + r > j`, so `matPow N k u j = 0`!
          have hzero : matPow (strictPart A) k u j = 0 :=
            strictPart_pow_shift A k u j (by omega)
          rw [hzero, Int.mul_zero]
      · unfold strictPart; simp [hiu]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; unfold matInvUT
    rw [sumFinInt_single ⟨0, hm⟩]
    · simp [altSign, matPow, matId]
    · intro t ht
      have htpos : 1 ≤ t.val := by
        have hne : t.val ≠ 0 := fun e => ht (Fin.ext e)
        omega
      rw [strictPart_pow_shift A t.val i i (by omega), Int.mul_zero]
  · intro i j hlt; unfold matInvUT
    apply sumFinInt_zero'; intro t
    rw [strictPart_pow_shift A t.val i j (by omega), Int.mul_zero]
  · intro i j hlt hgap; unfold matInvUT
    apply sumFinInt_zero'; intro t
    cases ht : t.val with
    | zero =>
      simp only [matPow, matId]
      have hne : i ≠ j := fun e => by subst e; omega
      simp [hne]
    | succ k =>
      rw [hpow_filt (k + 1) i j (by omega) hgap, Int.mul_zero]

/-- Group commutator `[A, B] = A * B * A⁻¹ * B⁻¹` in `UT_m(ℤ)`. -/
def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matMul (matMul (matMul A B) (matInvUT A)) (matInvUT B)

/-- **UNCONDITIONAL ALL-`s` COMMUTATOR FILTRATION THEOREM (`[F_{r1}, F_{r2}] ⊆ F_{r1 + r2}`):**
    For EVERY matrix size `m ≥ 1` and EVERY `r1, r2 ≥ 1`, if `A ∈ F_{r1}(UT_m(ℤ))` and
    `B ∈ F_{r2}(UT_m(ℤ))`, then `[A, B] ∈ F_{r1 + r2}(UT_m(ℤ))`!
    Proof: `A B = B A (mod F_{r1 + r2})` because `(A B - B A)_{i, j} = ∑_{i < k < j} (A_{ik} B_{kj} - B_{ik} A_{kj})`
    vanishes whenever `j - i < r1 + r2`! Multiplying on the right by `(B A)⁻¹ = A⁻¹ B⁻¹` yields `[A, B] ∈ F_{r1 + r2}`! -/
theorem commutator_inFilt_add {m : Nat} (hm : 0 < m) {r1 r2 : Nat} {A B : Mat m}
    (hA : InFilt r1 A) (hB : InFilt r2 B) :
    InFilt (r1 + r2) (matComm A B) := by
  have hAi := matInvUT_inFilt hm hA
  have hBi := matInvUT_inFilt hm hB
  have hUT_AB : IsUT (matMul A B) := (matMul_inFilt (inFilt_one_iff_isUT A |>.mpr hA.1)
    (inFilt_one_iff_isUT B |>.mpr hB.1)).1
  have hUT_C : IsUT (matComm A B) := by
    have h1 := matMul_inFilt (inFilt_one_iff_isUT _ |>.mpr hUT_AB) (inFilt_one_iff_isUT _ |>.mpr hAi.1)
    exact (matMul_inFilt h1 (inFilt_one_iff_isUT _ |>.mpr hBi.1)).1
  refine ⟨hUT_C, ?_⟩
  -- Key lemma: `(A B)_{i, j} = (B A)_{i, j}` for ALL `i, j` with `j < i + r1 + r2`!
  have hAB_eq_BA : ∀ u v : Fin m, v.val < u.val + (r1 + r2) → matMul A B u v = matMul B A u v := by
    intro u v hgap
    by_cases huv : v.val < u.val
    · rw [hUT_AB.2 u v huv]
      have hUT_BA : IsUT (matMul B A) := (matMul_inFilt (inFilt_one_iff_isUT B |>.mpr hB.1)
        (inFilt_one_iff_isUT A |>.mpr hA.1)).1
      exact (hUT_BA.2 u v huv).symm
    · by_cases heq : u = v
      · rw [heq]
        have hUT_BA : IsUT (matMul B A) := (matMul_inFilt (inFilt_one_iff_isUT B |>.mpr hB.1)
          (inFilt_one_iff_isUT A |>.mpr hA.1)).1
        exact (hUT_AB.1 v).trans (hUT_BA.1 v).symm
      · unfold matMul
        have hsum_AB : sumFinInt (fun k => A u k * B k v) = B u v + A u v := by
          have hsplit : ∀ k : Fin m, A u k * B k v =
              (if k = u then B u v else 0) + (if k = v then A u v else 0) := by
            intro k
            by_cases hku : k = u
            · rw [hku]; simp [heq, hA.1.1 u]
            · by_cases hkv : k = v
              · rw [hkv]
                have hvu : v ≠ u := fun e => heq e.symm
                simp [hvu, hB.1.1 v]
              · simp only [hku, hkv, ↓reduceIte, Int.add_zero]
                have hne_u : k.val ≠ u.val := fun e => hku (Fin.ext e)
                have hne_v : k.val ≠ v.val := fun e => hkv (Fin.ext e)
                by_cases hk1 : k.val < u.val
                · rw [hA.1.2 u k hk1, Int.zero_mul]
                · by_cases hk2 : v.val < k.val
                  · rw [hB.1.2 k v hk2, Int.mul_zero]
                  · by_cases hA_zero : k.val < u.val + r1
                    · rw [hA.2 u k (by omega) hA_zero, Int.zero_mul]
                    · rw [hB.2 k v (by omega) (by omega), Int.mul_zero]
          rw [sumFinInt_congr' hsplit, sumFinInt_add',
              sumFinInt_single u _ (fun k hk => by simp [hk]),
              sumFinInt_single v _ (fun k hk => by simp [hk])]
          simp
        have hsum_BA : sumFinInt (fun k => B u k * A k v) = A u v + B u v := by
          have hsplit : ∀ k : Fin m, B u k * A k v =
              (if k = u then A u v else 0) + (if k = v then B u v else 0) := by
            intro k
            by_cases hku : k = u
            · rw [hku]; simp [heq, hB.1.1 u]
            · by_cases hkv : k = v
              · rw [hkv]
                have hvu : v ≠ u := fun e => heq e.symm
                simp [hvu, hA.1.1 v]
              · simp only [hku, hkv, ↓reduceIte, Int.add_zero]
                have hne_u : k.val ≠ u.val := fun e => hku (Fin.ext e)
                have hne_v : k.val ≠ v.val := fun e => hkv (Fin.ext e)
                by_cases hk1 : k.val < u.val
                · rw [hB.1.2 u k hk1, Int.zero_mul]
                · by_cases hk2 : v.val < k.val
                  · rw [hA.1.2 k v hk2, Int.mul_zero]
                  · by_cases hB_zero : k.val < u.val + r2
                    · rw [hB.2 u k (by omega) hB_zero, Int.zero_mul]
                    · rw [hA.2 k v (by omega) (by omega), Int.mul_zero]
          rw [sumFinInt_congr' hsplit, sumFinInt_add',
              sumFinInt_single u _ (fun k hk => by simp [hk]),
              sumFinInt_single v _ (fun k hk => by simp [hk])]
          simp
        rw [hsum_AB, hsum_BA]; omega
  intro i j hlt hgap
  let Q := matMul (matInvUT A) (matInvUT B)
  have hQ_UT : IsUT Q := (matMul_inFilt (inFilt_one_iff_isUT _ |>.mpr hAi.1)
    (inFilt_one_iff_isUT _ |>.mpr hBi.1)).1
  have hBA_Q : matMul (matMul B A) Q = matId m := by
    calc matMul (matMul B A) (matMul (matInvUT A) (matInvUT B))
        = matMul B (matMul A (matMul (matInvUT A) (matInvUT B))) := matMul_assoc B A _
      _ = matMul B (matMul (matMul A (matInvUT A)) (matInvUT B)) := by rw [← matMul_assoc A (matInvUT A) (matInvUT B)]
      _ = matMul B (matInvUT B) := by rw [matMul_matInvUT_right hm hA.1, matMul_id_left]
      _ = matId m := matMul_matInvUT_right hm hB.1
  have hcomm_Q : matComm A B = matMul (matMul A B) Q := by
    unfold matComm; exact matMul_assoc (matMul A B) (matInvUT A) (matInvUT B)
  rw [hcomm_Q]
  have hsame : matMul (matMul A B) Q i j = matMul (matMul B A) Q i j := by
    change sumFinInt (fun k => matMul A B i k * Q k j) = sumFinInt (fun k => matMul B A i k * Q k j)
    apply sumFinInt_congr'; intro k
    by_cases hkj : j.val < k.val
    · rw [hQ_UT.2 k j hkj, Int.mul_zero, Int.mul_zero]
    · rw [hAB_eq_BA i k (by omega)]
  rw [hsame, hBA_Q]
  unfold matId
  have hne : i ≠ j := fun e => by subst e; omega
  simp [hne]

/-- Iterated left-nested commutator `iterComm g [h_1, ..., h_k] = [...[g, h_1], ..., h_k]`. -/
def iterComm {m : Nat} (g : Mat m) : List (Mat m) → Mat m
  | [] => g
  | h :: hs => iterComm (matComm g h) hs

/-- **UNCONDITIONAL ALL-`s` NILPOTENCY OF `UT_{s+1}(ℤ)` (`OP-15`, `OP-11`, `OP-21`):**
    For EVERY `s ≥ 1`, ANY `g ∈ UT_{s+1}(ℤ)`, and ANY list `hs` of `s` matrices in `UT_{s+1}(ℤ)`,
    the `(s+1)`-fold commutator `iterComm g hs = I`!
    *(Upgrades Campaign v63's single `s = 2` `H_3(ℤ)` theorem to ALL `s ∈ ℕ`!)* -/
theorem ut_all_s_is_s_step_nilpotent (s : Nat) (g : Mat (s + 1)) (hg : IsUT g)
    (hs : List (Mat (s + 1))) (hhs : ∀ h ∈ hs, IsUT h) (hlen : hs.length = s) :
    iterComm g hs = matId (s + 1) := by
  have hgen : ∀ (r : Nat) (x : Mat (s + 1)) (l : List (Mat (s + 1))),
      InFilt r x → (∀ h ∈ l, IsUT h) → InFilt (r + l.length) (iterComm x l) := by
    intro r x l
    induction l generalizing r x with
    | nil => intro hx _; simpa [iterComm] using hx
    | cons h t ih =>
      intro hx hall
      simp only [iterComm, List.length_cons]
      have hh : InFilt 1 h := (inFilt_one_iff_isUT h).mpr (hall h (List.mem_cons_self ..))
      have hcomm : InFilt (r + 1) (matComm x h) := commutator_inFilt_add (Nat.succ_pos s) hx hh
      have hres := ih (r + 1) (matComm x h) hcomm (fun u hu => hall u (List.mem_cons_of_mem h hu))
      have heq : r + 1 + t.length = r + (t.length + 1) := by omega
      rw [heq] at hres
      exact hres
  have htop := hgen 1 g hs ((inFilt_one_iff_isUT g).mpr hg) hhs
  rw [hlen, Nat.add_comm 1 s] at htop
  exact inFilt_top_eq_id _ htop

/-- Elementary transvection matrix `E_{a, b} = I + e_{a,b}` (`a < b`). -/
def elemTransv {m : Nat} (a b : Fin m) : Mat m :=
  fun i j => if i = j then 1 else if i = a ∧ j = b then 1 else 0

theorem elemTransv_isUT {m : Nat} {a b : Fin m} (hab : a.val < b.val) : IsUT (elemTransv a b) := by
  refine ⟨fun i => by simp [elemTransv], fun i j hlt => ?_⟩
  unfold elemTransv
  have hne : i ≠ j := fun e => by subst e; omega
  have hnot : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => by subst hi; subst hj; omega
  simp [hne, hnot]

/-- Exact commutator of adjacent transvections: `[E_{a, b}, E_{b, c}] = E_{a, c}` for `a < b < c`! -/
theorem elemTransv_comm {m : Nat} (hm : 0 < m) {a b c : Fin m}
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    matComm (elemTransv a b) (elemTransv b c) = elemTransv a c := by
  have hac : a.val < c.val := Nat.lt_trans hab hbc
  have hA := elemTransv_isUT hab
  have hB := elemTransv_isUT hbc
  have hC := elemTransv_isUT hac
  -- Equivalent to proving `E_{a,b} * E_{b,c} = E_{a,c} * E_{b,c} * E_{a,b}`!
  have hcheck : matMul (elemTransv a b) (elemTransv b c) =
                matMul (matMul (elemTransv a c) (elemTransv b c)) (elemTransv a b) := by
    have hab_ne : a ≠ b := fun e => by subst e; omega
    have hba_ne : b ≠ a := fun e => hab_ne e.symm
    have hac_ne : a ≠ c := fun e => by subst e; omega
    have hca_ne : c ≠ a := fun e => hac_ne e.symm
    have hbc_ne : b ≠ c := fun e => by subst e; omega
    have hcb_ne : c ≠ b := fun e => hbc_ne e.symm
    funext i j
    unfold matMul elemTransv
    -- Compute LHS `(E_{a,b} E_{b,c})_{i,j}` and RHS `(E_{a,c} E_{b,c} E_{a,b})_{i,j}` by direct single/pair sums!
    have hL : sumFinInt (fun k =>
        (if i = k then (1 : Int) else if i = a ∧ k = b then 1 else 0) *
        (if k = j then (1 : Int) else if k = b ∧ j = c then 1 else 0)) =
        (if i = j then 1 else 0) + (if i = a ∧ j = b then 1 else 0) +
        (if i = b ∧ j = c then 1 else 0) + (if i = a ∧ j = c then 1 else 0) := by
      have hterm : ∀ k : Fin m,
          (if i = k then (1 : Int) else if i = a ∧ k = b then 1 else 0) *
          (if k = j then (1 : Int) else if k = b ∧ j = c then 1 else 0) =
          (if k = i then (if i = j then 1 else if i = b ∧ j = c then 1 else 0) else 0) +
          (if k = b then (if i = a then (if b = j then 1 else if j = c then 1 else 0) else 0) else 0) := by
        intro k
        by_cases hki : k = i
        · rw [hki]
          by_cases hib : i = b
          · rw [hib]; simp [hba_ne]
          · simp [hib]
        · by_cases hkb : k = b
          · have hbi : b ≠ i := fun e => hki (hkb.trans e)
            have hib : i ≠ b := fun e => hbi e.symm
            rw [hkb]
            by_cases hia : i = a
            · rw [hia]; simp [hab_ne, hba_ne]
            · simp [hib, hbi, hia]
          · have hik : i ≠ k := fun e => hki e.symm
            simp [hik, hki, hkb]
      rw [sumFinInt_congr' hterm, sumFinInt_add',
          sumFinInt_single i _ (fun k hk => by simp [hk]),
          sumFinInt_single b _ (fun k hk => by simp [hk])]
      by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hjb : j = b <;> by_cases hjc : j = c <;>
        simp [hij, hia, hib, hjb, hjc] <;>
        (try subst_vars) <;>
        (try omega)
    have hmid : ∀ i' k' : Fin m,
        sumFinInt (fun u =>
          (if i' = u then (1 : Int) else if i' = a ∧ u = c then 1 else 0) *
          (if u = k' then (1 : Int) else if u = b ∧ k' = c then 1 else 0)) =
        (if i' = k' then 1 else 0) + (if i' = a ∧ k' = c then 1 else 0) +
        (if i' = b ∧ k' = c then 1 else 0) := by
      intro i' k'
      have ht : ∀ u : Fin m,
          (if i' = u then (1 : Int) else if i' = a ∧ u = c then 1 else 0) *
          (if u = k' then (1 : Int) else if u = b ∧ k' = c then 1 else 0) =
          (if u = i' then (if i' = k' then 1 else if i' = b ∧ k' = c then 1 else 0) else 0) +
          (if u = c then (if i' = a ∧ c = k' then 1 else 0) else 0) := by
        intro u
        by_cases hui : u = i'
        · rw [hui]
          by_cases hic : i' = c
          · rw [hic]; simp [hca_ne, hcb_ne]
          · simp [hic]
        · by_cases huc : u = c
          · have hci : c ≠ i' := fun e => hui (huc.trans e)
            have hic : i' ≠ c := fun e => hci e.symm
            rw [huc]
            by_cases hia : i' = a
            · rw [hia]
              by_cases hck : c = k'
              · rw [← hck]; simp [hac_ne, hca_ne]
              · simp [hac_ne, hca_ne, hcb_ne, hck]
            · simp [hci, hic, hcb_ne, hia]
          · have hiu : i' ≠ u := fun e => hui e.symm
            simp [hiu, hui, huc]
      rw [sumFinInt_congr' ht, sumFinInt_add',
          sumFinInt_single i' _ (fun u hu => by simp [hu]),
          sumFinInt_single c _ (fun u hu => by simp [hu])]
      by_cases hik : i' = k' <;> by_cases hia : i' = a <;> by_cases hib : i' = b <;>
        by_cases hkc : k' = c <;> simp [hik, hia, hib, hkc] <;>
        (try subst_vars) <;> (try omega)
    have hR : sumFinInt (fun k =>
        sumFinInt (fun u =>
          (if i = u then (1 : Int) else if i = a ∧ u = c then 1 else 0) *
          (if u = k then (1 : Int) else if u = b ∧ k = c then 1 else 0)) *
        (if k = j then (1 : Int) else if k = a ∧ j = b then 1 else 0)) =
        (if i = j then 1 else 0) + (if i = a ∧ j = b then 1 else 0) +
        (if i = b ∧ j = c then 1 else 0) + (if i = a ∧ j = c then 1 else 0) := by
      have hsub : ∀ k : Fin m,
          sumFinInt (fun u =>
            (if i = u then (1 : Int) else if i = a ∧ u = c then 1 else 0) *
            (if u = k then (1 : Int) else if u = b ∧ k = c then 1 else 0)) *
          (if k = j then (1 : Int) else if k = a ∧ j = b then 1 else 0) =
          (if k = i then (if i = j then 1 else if i = a ∧ j = b then 1 else 0) else 0) +
          (if k = c then ((if i = a then 1 else 0) + (if i = b then 1 else 0)) * (if c = j then 1 else 0) else 0) := by
        intro k
        rw [hmid i k]
        by_cases hki : k = i
        · rw [hki]
          by_cases hic : i = c
          · rw [hic]; simp [hca_ne, hcb_ne]
          · simp [hic]
        · by_cases hkc : k = c
          · have hci : c ≠ i := fun e => hki (hkc.trans e)
            have hic : i ≠ c := fun e => hci e.symm
            rw [hkc]; simp [hci, hic, hca_ne]
          · have hik : i ≠ k := fun e => hki e.symm
            simp [hik, hki, hkc]
      rw [sumFinInt_congr' hsub, sumFinInt_add',
          sumFinInt_single i _ (fun k hk => by simp [hk]),
          sumFinInt_single c _ (fun k hk => by simp [hk])]
      by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hjb : j = b <;> by_cases hjc : j = c
      all_goals
        have hcj_iff : (c = j) ↔ (j = c) := eq_comm
        simp only [hij, hia, hib, hjb, hjc, hcj_iff, hab_ne, hba_ne, hbc_ne, hcb_ne,
                   ↓reduceIte, and_true, and_false]
        try omega
        try (exfalso; subst_vars; omega)
    rw [hL, hR]
  -- Multiply `hcheck` on the right by `E_{a,b}⁻¹ * E_{b,c}⁻¹`!
  calc matComm (elemTransv a b) (elemTransv b c)
      = matMul (matMul (matMul (elemTransv a b) (elemTransv b c)) (matInvUT (elemTransv a b)))
          (matInvUT (elemTransv b c)) := rfl
    _ = matMul (matMul (matMul (matMul (elemTransv a c) (elemTransv b c)) (elemTransv a b))
          (matInvUT (elemTransv a b))) (matInvUT (elemTransv b c)) := by rw [hcheck]
    _ = matMul (matMul (matMul (elemTransv a c) (elemTransv b c))
          (matMul (elemTransv a b) (matInvUT (elemTransv a b)))) (matInvUT (elemTransv b c)) := by
          rw [matMul_assoc (matMul (elemTransv a c) (elemTransv b c))]
    _ = matMul (matMul (elemTransv a c) (elemTransv b c)) (matInvUT (elemTransv b c)) := by
          rw [matMul_matInvUT_right hm hA, matMul_id_right]
    _ = matMul (elemTransv a c) (matMul (elemTransv b c) (matInvUT (elemTransv b c))) := by
          rw [matMul_assoc]
    _ = elemTransv a c := by
          rw [matMul_matInvUT_right hm hB, matMul_id_right]

/-- **EXACT SHARP NILPOTENCY CLASS `= s` FOR EVERY `s ≥ 1` (`OP-15`, `OP-21`):**
    Exhibits an explicit `(s-1)`-fold commutator of elementary transvections in `UT_{s+1}(ℤ)`
    equal to `E_{0, s} ≠ I`! Together with `ut_all_s_is_s_step_nilpotent`, this proves that
    the nilpotency class of `UT_{s+1}(ℤ)` is **EXACTLY `s`** for EVERY `s ≥ 1`! -/
theorem ut_all_s_exact_class_witness (s : Nat) (hs : 1 ≤ s) :
    ∃ (g : Mat (s + 1)) (ls : List (Mat (s + 1))),
      IsUT g ∧ (∀ h ∈ ls, IsUT h) ∧ ls.length = s - 1 ∧
      iterComm g ls = elemTransv ⟨0, by omega⟩ ⟨s, by omega⟩ ∧
      iterComm g ls ≠ matId (s + 1) := by
  -- Build by induction on `k` (`1 ≤ k ≤ s`): `∃ ls` of length `k - 1` with `iterComm E_{0,1} ls = E_{0,k}`!
  have hbuild : ∀ (k : Nat) (hk1 : 1 ≤ k) (hks : k ≤ s),
      ∃ ls : List (Mat (s + 1)),
        (∀ h ∈ ls, IsUT h) ∧ ls.length = k - 1 ∧
        iterComm (elemTransv ⟨0, by omega⟩ ⟨1, by omega⟩) ls = elemTransv ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro h1 _; omega
    | succ r ih =>
      intro hr1 hrs
      cases r with
      | zero =>
        exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩
      | succ r' =>
        have ⟨ls, hls_ut, hls_len, hls_eq⟩ := ih (by omega) (by omega)
        let eNext := elemTransv (⟨r' + 1, by omega⟩ : Fin (s + 1)) ⟨r' + 2, by omega⟩
        refine ⟨ls ++ [eNext], ?_, ?_, ?_⟩
        · intro h hh
          rcases List.mem_append.mp hh with h1 | h2
          · exact hls_ut h h1
          · rw [List.mem_singleton.mp h2]
            exact elemTransv_isUT (by dsimp only; omega)
        · rw [List.length_append, hls_len, List.length_singleton]; omega
        · -- `iterComm g (ls ++ [eNext]) = matComm (iterComm g ls) eNext`!
          have happ : ∀ (x : Mat (s + 1)) (l : List (Mat (s + 1))) (y : Mat (s + 1)),
              iterComm x (l ++ [y]) = matComm (iterComm x l) y := by
            intro x l y
            induction l generalizing x with
            | nil => rfl
            | cons a t iht => exact iht (matComm x a)
          rw [happ, hls_eq]
          exact elemTransv_comm (Nat.succ_pos s) (by dsimp only; omega) (by dsimp only; omega)
  have ⟨ls, hls_ut, hls_len, hls_eq⟩ := hbuild s hs (Nat.le_refl s)
  refine ⟨elemTransv ⟨0, by omega⟩ ⟨1, by omega⟩, ls,
    elemTransv_isUT (by dsimp only; omega), hls_ut, hls_len, hls_eq, ?_⟩
  rw [hls_eq]
  intro heq
  have hval := congrFun (congrFun heq ⟨0, by omega⟩) ⟨s, by omega⟩
  unfold elemTransv matId at hval
  simp at hval
  omega

end AllOrderFrontier.P4NilBohrAndAllSNilpotent
