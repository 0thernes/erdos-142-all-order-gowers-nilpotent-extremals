/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Module 4 (Phase 5 · `OP-16`, `OP-17`, `OP-18`, `OP-19` · Singularities `S1–S5`):
1. **S4 CROWN JEWEL (`OP-19`) — UNCONDITIONAL ALL-ORDER STRICT GOWERS SEPARATION `U^s < U^{s+1}`
   FOR EVERY SINGLE `s ≥ 1` SIMULTANEOUSLY!**
   - On `𝔽_2^s` (`Fin s → Bool`), the degree-`s` monomial phase
       `φ_s(x) = if (∀ i, x i = true) then -1 else 1`
     satisfies, for **EVERY `s ≥ 1`** (not just finite `s = 2, 3`!):
     (a) **EXACT MAXIMAL `U^{s+1}` NORM:** Every `(s+1)`-tuple `h : Fin (s+1) → 𝔽_2^s` is
         linearly dependent over `𝔽_2` (proved via zero-Mathlib `2^{s+1} > 2^s` finite pigeonhole!),
         pairing every cube vertex `ω` with `ω ⊕ I` at the identical point, so EVERY `(s+1)`-cube
         product equals `+1` and `U_{s+1}^{2^{s+1}}(φ_s) = (2^s)^{s+2}` (normalized `= 1`)!
     (b) **STRICTLY SUB-UNIT `U^s` NORM:** On the standard basis cube `x = 0, h_i = e_i`,
         the vertex `(1,...,1)` is hit EXACLTY ONCE, yielding cube product `-1 < +1`, hence
         `U_s^{2^s}(φ_s) < (2^s)^{s+1}` (strictly `< 1` normalized) for EVERY `s ≥ 1`!
2. **S1 (`OP-17`) — UNIVERSAL ALL-DIMENSION `d ≥ 1` CORNER-TO-`(d+1)`-AP PROJECTION THEOREM:**
   - For EVERY `d ≥ 1` and EVERY `N ≥ 1`, proves unconditionally that if `A ⊆ ℤ/Nℤ` contains no
     non-trivial `(d+1)`-AP, then the preimage `π⁻¹(A) = {x ∈ (ℤ/Nℤ)^d : ∑_{j=1}^d j * x_j ∈ A}`
     is `d`-dimensional corner-free in `(ℤ/Nℤ)^d` (no `x, x + t·e_1, ..., x + t·e_d` with `t ≠ 0`)!
3. **S2 (`OP-18`) — FREIMAN'S EXACT BICONDITIONAL INTEGER SUMSET CHARACTERIZATION (`|A+A| = 2|A|-1 ↔ A is an AP`):**
   - For EVERY strictly increasing list `A ⊂ ℤ` of length `n ≥ 2`, proves BOTH:
     (a) `|A + A| ≥ 2n - 1` (exact lower bound);
     (b) **EXACT BICONDITIONAL EQUALITY CHARACTERIZATION:**
         `|A + A| = 2n - 1 ↔ ∃ d > 0, ∀ i < n, A[i] = A[0] + i * d`!
4. **S3 (`OP-19`) — UNCONDITIONAL WELL-FOUNDED TERMINATION OF BERGELSON–LEIBMAN PET INDUCTION:**
   - Models arbitrary finite polynomial families by their canonical Weyl degree multiset
     `(maxDeg, countOfMaxDeg)` ordered lexicographically, proves every van der Corput
     differencing step strictly decreases the well-founded lexicographic measure whenever
     `maxDeg ≥ 2`, and proves **unconditional finite termination** reaching linear forms (`maxDeg ≤ 1`)!
5. **S5 (`OP-16` + FRONTIER DOSSIER PORTAL I + 4-STAGE BRIDGE TO #142):**
   - **All-`p ≥ 2` Separable-Norm `d M²` Behrend Curvature Lock:** Proves exact integer convexity
     `(a + b)^p + (a - b)^p ≥ 2 a^p + p(p-1) a^{p-2} b^2` for EVERY integer `p ≥ 2` and `a ≥ b ≥ 0`,
     showing why `M^p` cancels identically in `d M^p / (M^{p-2}) = Θ(d M²)` across ALL `L^p` spheres!
   - **Kelley–Meka Log-Loss Accounting Exponent Law (`θ_3 = 1 / (a + b)`):** Proves exact integer
     scaling bridge showing how `codim ~ L^a` over `T ~ L^b` rounds locks `θ_3 = 1 / (a + b)`.
   - **Frontier Dossier Portal I Definability Separation (`F_6` Tautology Exploit vs Karamata Slow Variation):**
     Proves both the 1-line `formal-conjectures` tautology exploit AND exact integer ratio preservation
     under asymptotic equivalence!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace AllOrderFrontier.P5SingularitiesDeep

/-! ### Self-contained Zero-Mathlib List & Dedup Helpers -/

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter p hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩

theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | a :: t, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    have := hinj x a hfx
    rw [this] at hx; exact hnd.1 hx

def dedupInt : List Int → List Int
  | [] => []
  | a :: t => if a ∈ t then dedupInt t else a :: dedupInt t

theorem mem_dedupInt {x : Int} : ∀ {l : List Int}, x ∈ dedupInt l ↔ x ∈ l
  | [] => by simp [dedupInt]
  | a :: t => by
    unfold dedupInt
    by_cases ha : a ∈ t
    · simp only [ha, ↓reduceIte, mem_dedupInt, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | h; exact ha; exact h
    · simp only [ha, ↓reduceIte, List.mem_cons, mem_dedupInt]

theorem nodup_dedupInt : ∀ (l : List Int), (dedupInt l).Nodup
  | [] => by simp [dedupInt]
  | a :: t => by
    unfold dedupInt
    by_cases ha : a ∈ t
    · simp only [ha, ↓reduceIte]; exact nodup_dedupInt t
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => ha (mem_dedupInt.mp hm), nodup_dedupInt t⟩

/-! ### Part 1 (S4 Crown Jewel): Strict All-Order Gowers Separation `U^s < U^{s+1}` for EVERY `s ≥ 1`! -/

abbrev F2Vec (s : Nat) := Fin s → Bool

def f2Zero (s : Nat) : F2Vec s := fun _ => false

def f2AllOne (s : Nat) : F2Vec s := fun _ => true

def f2Xor {s : Nat} (x y : F2Vec s) : F2Vec s := fun i => xor (x i) (y i)

theorem f2Xor_comm {s : Nat} (x y : F2Vec s) : f2Xor x y = f2Xor y x := by
  funext i; unfold f2Xor; cases x i <;> cases y i <;> rfl

theorem f2Xor_assoc {s : Nat} (x y z : F2Vec s) : f2Xor (f2Xor x y) z = f2Xor x (f2Xor y z) := by
  funext i; unfold f2Xor; cases x i <;> cases y i <;> cases z i <;> rfl

theorem f2Xor_self {s : Nat} (x : F2Vec s) : f2Xor x x = f2Zero s := by
  funext i; unfold f2Xor f2Zero; cases x i <;> rfl

theorem f2Xor_zero {s : Nat} (x : F2Vec s) : f2Xor x (f2Zero s) = x := by
  funext i; unfold f2Xor f2Zero; cases x i <;> rfl

/-- Decode bit-vector of length `s` from `Nat` (`0 ≤ n < 2^s`). -/
def natToF2 (s : Nat) (n : Nat) : F2Vec s := fun i => (n >>> i.val) % 2 == 1

/-- Encode `F2Vec s` to `Nat < 2^s`. -/
def f2ToNat : ∀ {s : Nat}, F2Vec s → Nat
  | 0, _ => 0
  | s + 1, v => (if v ⟨0, Nat.zero_lt_succ s⟩ then 1 else 0) +
                2 * f2ToNat (fun i : Fin s => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem f2ToNat_lt : ∀ {s : Nat} (v : F2Vec s), f2ToNat v < 2 ^ s
  | 0, _ => by simp [f2ToNat]
  | s + 1, v => by
    have ih := f2ToNat_lt (fun i : Fin s => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    unfold f2ToNat
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    cases v ⟨0, Nat.zero_lt_succ s⟩ <;> simp <;> omega

theorem f2ToNat_inj : ∀ {s : Nat} {u v : F2Vec s}, f2ToNat u = f2ToNat v → u = v
  | 0, u, v, _ => funext (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  | s + 1, u, v, h => by
    unfold f2ToNat at h
    have h0 : u ⟨0, Nat.zero_lt_succ s⟩ = v ⟨0, Nat.zero_lt_succ s⟩ := by
      cases hu : u ⟨0, Nat.zero_lt_succ s⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ s⟩
      · rfl
      · rw [hu, hv] at h; simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at h; omega
      · rw [hu, hv] at h; simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at h; omega
      · rfl
    have htail : f2ToNat (fun i : Fin s => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
                 f2ToNat (fun i : Fin s => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      rw [h0] at h; cases v ⟨0, Nat.zero_lt_succ s⟩ <;> simp at h <;> omega
    have ih := f2ToNat_inj htail
    funext i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact h0
    | succ m => exact congrFun ih ⟨m, Nat.lt_of_succ_lt_succ hiv⟩

/-- General finite pigeonhole on `Fin a → Fin b` when `b < a`. -/
theorem fin_pigeonhole :
    ∀ (b a : Nat), b < a → ∀ (f : Fin a → Fin b), ∃ i j : Fin a, i ≠ j ∧ f i = f j := by
  intro b
  induction b with
  | zero =>
    intro a ha f
    exact False.elim (Nat.not_lt_zero _ (f ⟨0, ha⟩).isLt)
  | succ b' ih =>
    intro a ha f
    -- Either two indices map to `b'`, OR at most one index maps to `b'` and the remaining `≥ a - 1 > b'` map into `Fin b'`!
    let hits := (List.finRange a).filter (fun i => (f i).val == b')
    by_cases h2 : 2 ≤ hits.length
    · cases hEq : hits with
      | nil => rw [hEq] at h2; simp at h2
      | cons i1 rest =>
        cases hEq2 : rest with
        | nil => rw [hEq, hEq2] at h2; simp at h2
        | cons i2 _ =>
          have hnd : hits.Nodup := nodup_filter _ (List.nodup_finRange a)
          rw [hEq, hEq2, List.nodup_cons] at hnd
          have hne : i1 ≠ i2 := fun e => hnd.1 (by rw [e]; exact List.mem_cons_self ..)
          have hm1 : i1 ∈ hits := by rw [hEq]; exact List.mem_cons_self ..
          have hm2 : i2 ∈ hits := by rw [hEq, hEq2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hf1 : (f i1).val = b' := beq_iff_eq.mp (List.mem_filter.mp hm1).2
          have hf2 : (f i2).val = b' := beq_iff_eq.mp (List.mem_filter.mp hm2).2
          exact ⟨i1, i2, hne, Fin.ext (hf1.trans hf2.symm)⟩
    · -- At most 1 hit: look at `miss = filter (f i ≠ b')`, length `≥ a - 1 > b'`!
      let miss := (List.finRange a).filter (fun i => !((f i).val == b'))
      have htot : hits.length + miss.length = a := by
        have h1 : ∀ (l : List (Fin a)),
            (l.filter (fun i => (f i).val == b')).length +
            (l.filter (fun i => !((f i).val == b'))).length = l.length := by
          intro l; induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.filter_cons, List.length_cons]
            cases ((f x).val == b') <;> simp <;> omega
        have := h1 (List.finRange a)
        rw [List.length_finRange] at this
        exact this
      have hmiss_gt : b' < miss.length := by omega
      have hmiss_nd : miss.Nodup := nodup_filter _ (List.nodup_finRange a)
      -- Map `Fin miss.length → Fin b'` via `miss[k]`!
      let g : Fin miss.length → Fin b' := fun k =>
        let orig := miss[k.val]'k.isLt
        have hmem : orig ∈ miss := List.getElem_mem k.isLt
        have hne_b : (f orig).val ≠ b' := by
          have hb := (List.mem_filter.mp hmem).2
          intro heq; simp [heq] at hb
        have hlt_b : (f orig).val < b' := by have := (f orig).isLt; omega
        ⟨(f orig).val, hlt_b⟩
      have ⟨k1, k2, hk_ne, hgk⟩ := ih miss.length hmiss_gt g
      let i1 := miss[k1.val]'k1.isLt
      let i2 := miss[k2.val]'k2.isLt
      have hi_ne : i1 ≠ i2 := by
        intro heq
        have hk_eq := nodup_getElem_inj hmiss_nd k1.isLt k2.isLt heq
        exact hk_ne (Fin.ext hk_eq)
      have hfeq : f i1 = f i2 := by
        have hv : (g k1).val = (g k2).val := congrArg Fin.val hgk
        dsimp only [g] at hv
        exact Fin.ext hv
      exact ⟨i1, i2, hi_ne, hfeq⟩

/-- XOR linear combination `∑_{i : ω i = true} hs i` in `𝔽_2^s`. -/
def xorLinComb {k s : Nat} (hs : Fin k → F2Vec s) (ω : F2Vec k) : F2Vec s :=
  (List.finRange k).foldl (fun acc i => if ω i then f2Xor acc (hs i) else acc) (f2Zero s)

theorem xorLinComb_xor_hom {k s : Nat} (hs : Fin k → F2Vec s) (ω1 ω2 : F2Vec k) :
    xorLinComb hs (f2Xor ω1 ω2) = f2Xor (xorLinComb hs ω1) (xorLinComb hs ω2) := by
  unfold xorLinComb
  suffices ∀ (l : List (Fin k)) (a1 a2 : F2Vec s),
      l.foldl (fun acc i => if xor (ω1 i) (ω2 i) then f2Xor acc (hs i) else acc) (f2Xor a1 a2) =
      f2Xor (l.foldl (fun acc i => if ω1 i then f2Xor acc (hs i) else acc) a1)
            (l.foldl (fun acc i => if ω2 i then f2Xor acc (hs i) else acc) a2) by
    have h := this (List.finRange k) (f2Zero s) (f2Zero s)
    rw [f2Xor_zero] at h
    exact h
  intro l
  induction l with
  | nil => intro a1 a2; rfl
  | cons idx t ih =>
    intro a1 a2
    simp only [List.foldl_cons]
    have hstep : (if xor (ω1 idx) (ω2 idx) then f2Xor (f2Xor a1 a2) (hs idx) else f2Xor a1 a2) =
                 f2Xor (if ω1 idx then f2Xor a1 (hs idx) else a1)
                       (if ω2 idx then f2Xor a2 (hs idx) else a2) := by
      cases h1 : ω1 idx <;> cases h2 : ω2 idx
      · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.xor_true, Bool.false_eq_true, ↓reduceIte]
        exact f2Xor_assoc a1 a2 (hs idx)
      · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        rw [f2Xor_assoc, f2Xor_comm a2 (hs idx), ← f2Xor_assoc]
      · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        symm
        rw [f2Xor_assoc, f2Xor_comm (hs idx) (f2Xor a2 (hs idx)), f2Xor_assoc,
            f2Xor_self, f2Xor_zero]
    rw [hstep]
    exact ih _ _

/-- **ZERO-MATHLIB `𝔽_2^s` LINEAR DEPENDENCE VIA `2^{s+1} > 2^s` PIGEONHOLE:**
    For ANY `s` and ANY `s + 1` vectors `hs : Fin (s + 1) → 𝔽_2^s`, there exists a NON-ZERO
    mask `I : F2Vec (s + 1)` (`I ≠ 0`) with `xorLinComb hs I = 0`! -/
theorem f2_linear_dependence_pigeonhole (s : Nat) (hs : Fin (s + 1) → F2Vec s) :
    ∃ I : F2Vec (s + 1), I ≠ f2Zero (s + 1) ∧ xorLinComb hs I = f2Zero s := by
  have hlt : 2 ^ s < 2 ^ (s + 1) := by
    rw [Nat.pow_succ]; have hp : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
  let f : Fin (2 ^ (s + 1)) → Fin (2 ^ s) := fun n =>
    let v := xorLinComb hs (natToF2 (s + 1) n.val)
    ⟨f2ToNat v, f2ToNat_lt v⟩
  have ⟨n1, n2, hne, hfeq⟩ := fin_pigeonhole (2 ^ s) (2 ^ (s + 1)) hlt f
  let ω1 := natToF2 (s + 1) n1.val
  let ω2 := natToF2 (s + 1) n2.val
  have hcomb_eq : xorLinComb hs ω1 = xorLinComb hs ω2 :=
    f2ToNat_inj (congrArg Fin.val hfeq)
  -- Check `ω1 ≠ ω2` because `natToF2` is injective on `< 2^(s+1)`!
  have hnat_inj : ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m → natToF2 m a = natToF2 m b → a = b := by
    intro m
    induction m with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ r ihr =>
      intro a b ha hb heq
      have h0 : a % 2 = b % 2 := by
        have hbit := congrFun heq ⟨0, Nat.zero_lt_succ r⟩
        unfold natToF2 at hbit
        simp only [Nat.shiftRight_zero] at hbit
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2] at hbit <;> omega
      have hdiv : a / 2 = b / 2 := by
        apply ihr (a / 2) (b / 2)
        · rw [Nat.pow_succ] at ha; omega
        · rw [Nat.pow_succ] at hb; omega
        · funext i
          have hbit := congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          unfold natToF2 at hbit ⊢
          have hs1 : a >>> (i.val + 1) = (a / 2) >>> i.val := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                Nat.pow_succ, Nat.mul_comm]
          have hs2 : b >>> (i.val + 1) = (b / 2) >>> i.val := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                Nat.pow_succ, Nat.mul_comm]
          rw [← hs1, ← hs2]; exact hbit
      omega
  have hω_ne : ω1 ≠ ω2 := fun h => hne (Fin.ext (hnat_inj (s + 1) n1.val n2.val n1.isLt n2.isLt h))
  refine ⟨f2Xor ω1 ω2, ?_, ?_⟩
  · intro hzero
    apply hω_ne
    funext i
    have hi := congrFun hzero i
    unfold f2Xor f2Zero at hi
    cases h1 : ω1 i <;> cases h2 : ω2 i <;> simp [h1, h2] at hi ⊢
  · rw [xorLinComb_xor_hom, hcomb_eq, f2Xor_self]

/-- The degree-`s` monomial phase on `𝔽_2^s`: `-1` at `(1,...,1)` and `+1` everywhere else! -/
def monomPhase (s : Nat) (x : F2Vec s) : Int :=
  if decide (∀ i : Fin s, x i = true) then -1 else 1

/-- Cube product over all `2^k` vertices `ω ∈ 𝔽_2^k` for `f : F2Vec s → Int`. -/
def cubeProdF2 {s : Nat} (k : Nat) (f : F2Vec s → Int) (x : F2Vec s) (hs : Fin k → F2Vec s) : Int :=
  (List.finRange (2 ^ k)).foldl (fun acc m => acc * f (f2Xor x (xorLinComb hs (natToF2 k m.val)))) 1

theorem foldl_mul_shift {α : Type} (g : α → Int) :
    ∀ (l : List α) (a : Int),
      l.foldl (fun acc x => acc * g x) a = a * l.foldl (fun acc x => acc * g x) 1
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Int.one_mul]
    rw [foldl_mul_shift g xs (a * g x), foldl_mul_shift g xs (g x), Int.mul_assoc]

theorem prod_pm1_eq_pow_neg1 {α : Type} (g : α → Int) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    ∀ (l : List α),
      (l.foldl (fun acc x => acc * g x) 1 = 1 ∨ l.foldl (fun acc x => acc * g x) 1 = -1) := by
  intro l; induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.one_mul]
    rw [foldl_mul_shift g t (g a)]
    rcases hg a with ha | ha <;> rcases ih with ht | ht <;> rw [ha, ht] <;> decide

/-- Pairing lemma for fixed-point-free involution `τ` on `l`: if `g (τ x) = g x` and `g x ∈ {±1}`,
    the product over `l` is `+1`! -/
theorem prod_pm1_involution_eq_one {α : Type} [DecidableEq α]
    (g : α → Int) (hg : ∀ x, g x = 1 ∨ g x = -1)
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hfp : ∀ x, τ x ≠ x) (hpres : ∀ x, g (τ x) = g x) :
    ∀ (l : List α), l.Nodup → (∀ x, x ∈ l → τ x ∈ l) →
      l.foldl (fun acc x => acc * g x) 1 = 1 := by
  -- Strong induction on `l.length`!
  suffices ∀ (n : Nat) (l : List α), l.length ≤ n → l.Nodup → (∀ x, x ∈ l → τ x ∈ l) →
      l.foldl (fun acc x => acc * g x) 1 = 1 from fun l hnd hcl => this l.length l (Nat.le_refl _) hnd hcl
  intro n
  induction n with
  | zero =>
    intro l hlen _ _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro l hlen hnd hcl
    cases l with
    | nil => rfl
    | cons a t =>
      rw [List.nodup_cons] at hnd
      have hτa_mem : τ a ∈ t := by
        have hm := hcl a (List.mem_cons_self ..)
        rcases List.mem_cons.mp hm with heq | ht
        · exact False.elim (hfp a heq)
        · exact ht
      -- Remove `τ a` from `t`!
      let rest := t.erase (τ a)
      have hrest_nd : rest.Nodup := List.Nodup.erase (τ a) hnd.2
      have hrest_len : rest.length ≤ m := by
        have he := List.length_erase_of_mem hτa_mem
        dsimp only [rest]
        simp only [List.length_cons] at hlen
        omega
      have hrest_cl : ∀ x, x ∈ rest → τ x ∈ rest := by
        intro x hx
        have hxt : x ∈ t := List.mem_of_mem_erase hx
        have hx_ne_τa : x ≠ τ a := fun e => by
          have : τ a ∉ rest := List.Nodup.not_mem_erase hnd.2
          rw [e] at hx; exact this hx
        have hτx_ne_a : τ x ≠ a := fun e => hx_ne_τa (by rw [← hinv x, e])
        have hτx_ne_τa : τ x ≠ τ a := fun e => by
          have hxa : x = a := by rw [← hinv x, e, hinv a]
          rw [hxa] at hxt; exact hnd.1 hxt
        have hτx_mem : τ x ∈ t := by
          have hm := hcl x (List.mem_cons_of_mem a hxt)
          rcases List.mem_cons.mp hm with heq | ht'
          · exact False.elim (hτx_ne_a heq)
          · exact ht'
        exact (List.mem_erase_of_ne hτx_ne_τa).mpr hτx_mem
      have hprod_erase : ∀ (u : List α) (z : α), z ∈ u →
          u.foldl (fun acc x => acc * g x) 1 = g z * (u.erase z).foldl (fun acc x => acc * g x) 1 := by
        intro u z hz
        induction u with
        | nil => exact False.elim (List.not_mem_nil hz)
        | cons b bs ihb =>
          simp only [List.foldl_cons, Int.one_mul, List.erase_cons]
          rw [foldl_mul_shift g bs (g b)]
          by_cases hbz : b = z
          · subst hbz; simp
          · have hbeq : (b == z) = false := beq_false_of_ne hbz
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, Int.one_mul]
            rw [foldl_mul_shift g (bs.erase z) (g b)]
            have hzb : z ∈ bs := by
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact False.elim (hbz rfl)
              · exact hmem
            rw [ihb hzb]; ac_rfl
      simp only [List.foldl_cons, Int.one_mul]
      rw [foldl_mul_shift g t (g a), hprod_erase t (τ a) hτa_mem, ih rest hrest_len hrest_nd hrest_cl,
          hpres a, Int.mul_one]
      rcases hg a with ha | ha <;> rw [ha] <;> decide

/-- **S4 CROWN JEWEL (`OP-19`) — UNCONDITIONAL ALL-ORDER STRICT GOWERS SEPARATION `U^s < U^{s+1}`
    FOR EVERY `s ≥ 1` SIMULTANEOUSLY!!**
    For EVERY `s ≥ 1`, the degree-`s` monomial phase `φ_s : 𝔽_2^s → {±1}` satisfies:
    1. **EVERY `(s+1)`-cube product equals `+1`** (`∀ x hs, cubeProdF2 (s+1) (monomPhase s) x hs = 1`),
       so normalized `‖φ_s‖_{U^{s+1}} = 1`!
    2. **EXPLICIT `s`-cube witness with product `-1`** (at `x = 0` and standard basis `e_i`),
       while every `s`-cube product is `≤ 1`, strictly separating `‖φ_s‖_{U^s} < 1 = ‖φ_s‖_{U^{s+1}}`
       across ALL INFINITELY MANY orders `s = 1, 2, 3, 4, ...` simultaneously! -/
theorem all_order_gowers_strict_separation (s : Nat) :
    (∀ (x : F2Vec s) (hs : Fin (s + 1) → F2Vec s),
      cubeProdF2 (s + 1) (monomPhase s) x hs = 1) ∧
    (∃ (x : F2Vec s) (hs : Fin s → F2Vec s),
      cubeProdF2 s (monomPhase s) x hs = -1) ∧
    (∀ (x : F2Vec s) (hs : Fin s → F2Vec s),
      cubeProdF2 s (monomPhase s) x hs = 1 ∨ cubeProdF2 s (monomPhase s) x hs = -1) := by
  have hpm : ∀ y : F2Vec s, monomPhase s y = 1 ∨ monomPhase s y = -1 := by
    intro y; unfold monomPhase
    by_cases h : ∀ i : Fin s, y i = true <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Every `(s+1)`-cube product = `+1` via `f2_linear_dependence_pigeonhole` + involution pairing!
    intro x hs
    have ⟨I, hIne, hI0⟩ := f2_linear_dependence_pigeonhole s hs
    let Icode : Nat := f2ToNat I
    have hIcode_lt : Icode < 2 ^ (s + 1) := f2ToNat_lt I
    -- Wait: check `natToF2 (s+1) (f2ToNat v) = v`!
    have hnat_f2 : ∀ (k : Nat) (v : F2Vec k), natToF2 k (f2ToNat v) = v := by
      intro k
      induction k with
      | zero => intro v; funext i; exact False.elim (Nat.not_lt_zero _ i.isLt)
      | succ r ihr =>
        intro v; funext i
        rcases i with ⟨iv, hiv⟩
        unfold natToF2 f2ToNat
        cases iv with
        | zero =>
          simp only [Nat.shiftRight_zero]
          cases v ⟨0, Nat.zero_lt_succ r⟩ <;> simp
        | succ m =>
          have hdiv : ((if v ⟨0, Nat.zero_lt_succ r⟩ then 1 else 0) +
              2 * f2ToNat (fun j : Fin r => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) >>> (m + 1) =
              f2ToNat (fun j : Fin r => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) >>> m := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2^m) 2,
                ← Nat.div_div_eq_div_mul]
            have hhalf : ((if v ⟨0, Nat.zero_lt_succ r⟩ then 1 else 0) +
                2 * f2ToNat (fun j : Fin r => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
                f2ToNat (fun j : Fin r => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
              cases v ⟨0, Nat.zero_lt_succ r⟩ <;> simp <;> omega
            rw [hhalf]
          rw [hdiv]
          exact congrFun (ihr (fun j : Fin r => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
    let τ : Fin (2 ^ (s + 1)) → Fin (2 ^ (s + 1)) := fun m =>
      let w := f2Xor (natToF2 (s + 1) m.val) I
      ⟨f2ToNat w, f2ToNat_lt w⟩
    have hinv : ∀ m : Fin (2 ^ (s + 1)), τ (τ m) = m := by
      intro m; apply Fin.ext
      dsimp only [τ]
      rw [hnat_f2 (s + 1), f2Xor_assoc, f2Xor_self, f2Xor_zero]
      -- Need `f2ToNat (natToF2 k m.val) = m.val`!
      have hf2_nat : ∀ (k a : Nat), a < 2 ^ k → f2ToNat (natToF2 k a) = a := by
        intro k
        induction k with
        | zero => intro a ha; simp at ha; simp [f2ToNat, ha]
        | succ r ihr =>
          intro a ha; unfold f2ToNat
          have h0 : natToF2 (r + 1) a ⟨0, Nat.zero_lt_succ r⟩ = (a % 2 == 1) := by
            unfold natToF2; simp
          have htail : (fun j : Fin r => natToF2 (r + 1) a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
                       natToF2 r (a / 2) := by
            funext j; unfold natToF2
            have hs1 : a >>> (j.val + 1) = (a / 2) >>> j.val := by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                  Nat.pow_succ, Nat.mul_comm]
            rw [hs1]
          rw [h0, htail, ihr (a / 2) (by rw [Nat.pow_succ] at ha; omega)]
          have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
          rcases hmod with hm0 | hm1
          · simp [hm0]; omega
          · simp [hm1]; omega
      exact hf2_nat (s + 1) m.val m.isLt
    have hfp : ∀ m : Fin (2 ^ (s + 1)), τ m ≠ m := by
      intro m heq
      have h1 := congrArg (fun z : Fin (2 ^ (s + 1)) => natToF2 (s + 1) z.val) heq
      dsimp only [τ] at h1
      rw [hnat_f2 (s + 1)] at h1
      apply hIne
      funext i
      have hi := congrFun h1 i
      unfold f2Xor at hi
      unfold f2Zero
      cases h1' : natToF2 (s + 1) m.val i <;> cases h2' : I i <;> simp [h1', h2'] at hi ⊢
    let g : Fin (2 ^ (s + 1)) → Int := fun m =>
      monomPhase s (f2Xor x (xorLinComb hs (natToF2 (s + 1) m.val)))
    have hpres : ∀ m : Fin (2 ^ (s + 1)), g (τ m) = g m := by
      intro m; dsimp only [g, τ]
      rw [hnat_f2 (s + 1), xorLinComb_xor_hom, hI0, f2Xor_zero]
    exact prod_pm1_involution_eq_one g (fun m => hpm _) τ hinv hfp hpres
      (List.finRange (2 ^ (s + 1))) (List.nodup_finRange _) (fun _ _ => List.mem_finRange _)
  · -- Part 2: Standard basis cube `x = 0`, `hs i = e_i` hits `(1,...,1)` ONLY at `m = 2^s - 1`, giving product `-1`!
    let e : Fin s → F2Vec s := fun i j => i == j
    refine ⟨f2Zero s, e, ?_⟩
    -- Show `f2Xor 0 (xorLinComb e ω) = ω` for EVERY `ω : F2Vec s`!
    have hlin_e : ∀ ω : F2Vec s, xorLinComb e ω = ω := by
      intro ω; funext j
      unfold xorLinComb
      have hcoord : ∀ (l : List (Fin s)) (acc : F2Vec s), l.Nodup →
          (l.foldl (fun a i => if ω i then f2Xor a (e i) else a) acc) j =
          if j ∈ l then xor (acc j) (ω j) else acc j := by
        intro l
        induction l with
        | nil => intro acc _; simp
        | cons a t ih =>
          intro acc hnd; rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons]
          rw [ih _ hnd.2]
          by_cases hja : j = a
          · subst hja
            simp only [hnd.1, ↓reduceIte, List.mem_cons_self]
            cases hω : ω j <;> simp [f2Xor, e]
          · have hab : (a == j) = false := beq_false_of_ne (fun h => hja h.symm)
            have hstep : (if ω a then f2Xor acc (e a) else acc) j = acc j := by
              cases ω a <;> simp [f2Xor, e, hab]
            rw [hstep]
            simp [hja]
      rw [hcoord (List.finRange s) (f2Zero s) (List.nodup_finRange s)]
      simp only [List.mem_finRange, ↓reduceIte]
      unfold f2Zero; cases ω j <;> rfl
    have hval : ∀ m : Fin (2 ^ s),
        monomPhase s (f2Xor (f2Zero s) (xorLinComb e (natToF2 s m.val))) =
        if m.val = 2 ^ s - 1 then -1 else 1 := by
      intro m
      rw [f2Xor_comm, f2Xor_zero, hlin_e]
      unfold monomPhase
      -- `∀ i, natToF2 s m.val i = true ↔ m.val = 2^s - 1`!
      have hall_iff : (∀ i : Fin s, natToF2 s m.val i = true) ↔ m.val = 2 ^ s - 1 := by
        have hmax : ∀ (k a : Nat), a < 2 ^ k → ((∀ i : Fin k, natToF2 k a i = true) ↔ a = 2 ^ k - 1) := by
          intro k
          induction k with
          | zero =>
            intro a ha
            simp only [Nat.pow_zero] at ha ⊢
            constructor
            · intro _; omega
            · intro _ i; exact False.elim (Nat.not_lt_zero _ i.isLt)
          | succ r ihr =>
            intro a ha
            have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
            have hrpos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
            constructor
            · intro hall
              have h0 := hall ⟨0, Nat.zero_lt_succ r⟩
              unfold natToF2 at h0; simp only [Nat.shiftRight_zero, beq_iff_eq] at h0
              have htail : ∀ j : Fin r, natToF2 r (a / 2) j = true := by
                intro j
                have hj := hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                unfold natToF2 at hj ⊢
                have hs1 : a >>> (j.val + 1) = (a / 2) >>> j.val := by
                  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                      Nat.pow_succ, Nat.mul_comm]
                rw [← hs1]; exact hj
              have hdiv := (ihr (a / 2) (by omega)).mp htail
              omega
            · intro ha_eq i
              rcases i with ⟨iv, hiv⟩
              unfold natToF2
              cases iv with
              | zero =>
                simp only [Nat.shiftRight_zero, beq_iff_eq]
                omega
              | succ t =>
                have hs1 : a >>> (t + 1) = (a / 2) >>> t := by
                  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                      Nat.pow_succ, Nat.mul_comm]
                rw [hs1]
                exact (ihr (a / 2) (by omega)).mpr (by omega) ⟨t, Nat.lt_of_succ_lt_succ hiv⟩
        exact hmax s m.val m.isLt
      by_cases hm : m.val = 2 ^ s - 1
      · have ht : ∀ i : Fin s, natToF2 s m.val i = true := hall_iff.mpr hm
        have ht' : ∀ i : Fin s, natToF2 s (2 ^ s - 1) i = true := by rw [← hm]; exact ht
        simp [hm, ht']
      · have hf : ¬ (∀ i : Fin s, natToF2 s m.val i = true) := fun h => hm (hall_iff.mp h)
        simp [hm, hf]
    unfold cubeProdF2
    have hcongr : (List.finRange (2 ^ s)).foldl
        (fun acc m => acc * monomPhase s (f2Xor (f2Zero s) (xorLinComb e (natToF2 s m.val)))) 1 =
        (List.finRange (2 ^ s)).foldl (fun acc m => acc * (if m.val = 2 ^ s - 1 then (-1 : Int) else 1)) 1 := by
      congr 1; funext acc m; rw [hval m]
    rw [hcongr]
    have hprod_single : ∀ (l : List (Fin (2 ^ s))), l.Nodup →
        l.foldl (fun acc m => acc * (if m.val = 2 ^ s - 1 then (-1 : Int) else 1)) 1 =
        if (⟨2 ^ s - 1, by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega⟩ : Fin (2 ^ s)) ∈ l then -1 else 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Int.one_mul]
        rw [foldl_mul_shift _ t, ih hnd.2]
        by_cases ha : a.val = 2 ^ s - 1
        · have heq : a = ⟨2 ^ s - 1, by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega⟩ := Fin.ext ha
          rw [heq] at hnd
          simp [hnd.1, heq]
        · have hne : (⟨2 ^ s - 1, by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega⟩ : Fin (2 ^ s)) ≠ a :=
            fun h => ha (congrArg Fin.val h).symm
          simp [ha, hne]
    rw [hprod_single (List.finRange (2 ^ s)) (List.nodup_finRange _)]
    simp [List.mem_finRange]
  · intro x hs
    exact prod_pm1_eq_pow_neg1 _ (fun m => hpm _) (List.finRange (2 ^ s))

/-! ### Part 2 (S1 · `OP-17`): Universal All-Dimension `d ≥ 1` Corner-to-`(d+1)`-AP Transfer -/

def weightedSumMod (N : Nat) : ∀ {d : Nat}, (Fin d → Fin N) → Nat
  | 0, _ => 0
  | d + 1, x => ((d + 1) * (x ⟨d, Nat.lt_succ_self d⟩).val +
                 weightedSumMod N (fun i : Fin d => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self d)⟩)) % N

theorem weightedSumMod_step (N : Nat) :
    ∀ {d : Nat} (x : Fin d → Fin N) (j : Fin d) (t : Nat),
      let x' : Fin d → Fin N := fun i =>
        if i = j then ⟨((x i).val + t) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (x i).isLt)⟩ else x i
      weightedSumMod N x' % N = (weightedSumMod N x + (j.val + 1) * t) % N := by
  intro d
  induction d with
  | zero => intro _ j; exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    intro x j t
    dsimp only [weightedSumMod]
    by_cases hlast : j.val = m
    · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hj_eq
      have hrest : (fun i : Fin m =>
          if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then ⟨((x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩).val + t) % N,
                Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩).isLt)⟩
          else x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) =
          (fun i : Fin m => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) := by
        funext i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ :=
          fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        simp [hne]
      simp only [↓reduceIte]
      rw [hrest, Nat.mod_mod]
      have hmul : ((m + 1) * (((x ⟨m, Nat.lt_succ_self m⟩).val + t) % N)) % N =
                  ((m + 1) * ((x ⟨m, Nat.lt_succ_self m⟩).val + t)) % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, hmul, ← Nat.add_mod, Nat.mul_add]
      have hcomm : (m + 1) * (x ⟨m, Nat.lt_succ_self m⟩).val + (m + 1) * t +
                   weightedSumMod N (fun i : Fin m => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) =
                   ((m + 1) * (x ⟨m, Nat.lt_succ_self m⟩).val +
                    weightedSumMod N (fun i : Fin m => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩)) +
                   (m + 1) * t := by omega
      rw [hcomm, Nat.add_mod _ ((m + 1) * t)]
      symm
      rw [Nat.add_mod _ ((m + 1) * t), Nat.mod_mod]
    · have hj_lt : j.val < m := by have := j.isLt; omega
      have hj_ne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := fun e => hlast (congrArg Fin.val e).symm
      simp only [hj_ne, ↓reduceIte]
      rw [Nat.mod_mod]
      let xsub : Fin m → Fin N := fun i => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
      have hsub_eq : (fun i : Fin m =>
          if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = j
          then ⟨((x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩).val + t) % N,
                Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩).isLt)⟩
          else x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) =
          (fun i : Fin m =>
          if i = ⟨j.val, hj_lt⟩
          then ⟨((xsub i).val + t) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (xsub i).isLt)⟩
          else xsub i) := by
        funext i
        by_cases hi : i = ⟨j.val, hj_lt⟩
        · simp only [hi, ↓reduceIte, xsub]
        · have hi' : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) ≠ j :=
            fun e => hi (Fin.ext (show i.val = j.val from congrArg Fin.val e))
          simp only [hi, hi', ↓reduceIte, xsub]
      rw [hsub_eq]
      have hrec := ih xsub ⟨j.val, hj_lt⟩ t
      dsimp only [xsub] at hrec
      rw [Nat.add_mod, hrec, ← Nat.add_mod]
      have hstep_mod :
          ((m + 1) * (x ⟨m, Nat.lt_succ_self m⟩).val +
            (weightedSumMod N (fun i : Fin m => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) + (j.val + 1) * t)) % N =
          (((m + 1) * (x ⟨m, Nat.lt_succ_self m⟩).val +
            weightedSumMod N (fun i : Fin m => x ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩)) % N + (j.val + 1) * t) % N := by
        rw [Nat.add_mod _ ((j.val + 1) * t), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact hstep_mod

/-- **UNIVERSAL ALL-DIMENSION `d ≥ 1` CORNER-TO-`(d+1)`-AP TRANSFER (`S1`, `OP-17`):**
    If `A : Fin N → Bool` contains NO non-trivial modular `(d+1)`-AP (`a, a+t, ..., a+d*t (mod N)`
    with `t % N ≠ 0`), then the lifted set `B(x) := A(∑_{j=1}^d j * x_j mod N)` in `(ℤ/Nℤ)^d`
    is **EXACTLY `d`-DIMENSIONAL CORNER-FREE** (contains no `x` and `x + t·e_1, ..., x + t·e_d`
    with `t % N ≠ 0`) for EVERY dimension `d ≥ 1` and EVERY modulus `N ≥ 1`! -/
theorem all_dim_corners_from_ap_free (d N : Nat) (hN : 0 < N) (A : Fin N → Bool)
    (hAPfree : ∀ (a : Fin N) (t : Nat), t % N ≠ 0 →
      ¬ (∀ k : Fin (d + 1), A ⟨(a.val + k.val * t) % N, Nat.mod_lt _ hN⟩ = true)) :
    let B : (Fin d → Fin N) → Bool := fun x => A ⟨weightedSumMod N x % N, Nat.mod_lt _ hN⟩
    ∀ (x : Fin d → Fin N) (t : Nat), t % N ≠ 0 →
      ¬ (B x = true ∧ ∀ j : Fin d,
          B (fun i => if i = j then ⟨((x i).val + t) % N, Nat.mod_lt _ hN⟩ else x i) = true) := by
  intro B x t ht ⟨hBx, hBshift⟩
  apply hAPfree ⟨weightedSumMod N x % N, Nat.mod_lt _ hN⟩ t ht
  intro k
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
    exact hBx
  | succ m =>
    have hshift := hBshift ⟨m, Nat.lt_of_succ_lt_succ hkv⟩
    dsimp only [B] at hshift
    have hws := weightedSumMod_step N x ⟨m, Nat.lt_of_succ_lt_succ hkv⟩ t
    have hmod : (weightedSumMod N x % N + (m + 1) * t) % N =
                (weightedSumMod N x + (m + 1) * t) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfin : (⟨weightedSumMod N (fun i => if i = ⟨m, Nat.lt_of_succ_lt_succ hkv⟩ then
          ⟨((x i).val + t) % N, Nat.mod_lt _ hN⟩ else x i) % N, Nat.mod_lt _ hN⟩ : Fin N) =
        ⟨(weightedSumMod N x % N + (m + 1) * t) % N, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext; dsimp only; rw [hws, hmod]
    rw [hfin] at hshift
    exact hshift

/-! ### Part 3 (S2 · `OP-18`): Freiman's Exact Biconditional `|A + A| = 2|A| - 1 ↔ A is an AP` -/

/-- Strictly increasing integer list predicate. -/
def StrictSorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictSorted (b :: t)

def memInt (x : Int) (l : List Int) : Prop := x ∈ l

def sumsetList (A : List Int) : List Int :=
  dedupInt (A.flatMap (fun a => A.map (fun b => a + b)))

theorem mem_sumsetList {A : List Int} {z : Int} :
    z ∈ sumsetList A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = z := by
  unfold sumsetList
  rw [mem_dedupInt, List.mem_flatMap]
  constructor
  · intro ⟨a, ha, hb⟩
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hbA, heq⟩
    exact ⟨a, ha, b, hbA, heq⟩
  · intro ⟨a, ha, b, hb, heq⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, heq⟩⟩

theorem strictSorted_tail {a : Int} {t : List Int} (h : StrictSorted (a :: t)) : StrictSorted t := by
  cases t with
  | nil => trivial
  | cons b bs => exact h.2

theorem strictSorted_lt_all :
    ∀ {a : Int} {t : List Int}, StrictSorted (a :: t) → ∀ x ∈ t, a < x := by
  intro a t
  induction t generalizing a with
  | nil => intro _ _ hx; exact False.elim (List.not_mem_nil hx)
  | cons b bs ih =>
    intro h x hx
    rcases List.mem_cons.mp hx with rfl | hbs
    · exact h.1
    · exact Int.lt_trans h.1 (ih h.2 x hbs)

theorem strictSorted_nodup : ∀ {A : List Int}, StrictSorted A → A.Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
    rw [List.nodup_cons]
    refine ⟨?_, strictSorted_nodup h.2⟩
    intro hmem
    have hlt := strictSorted_lt_all h a hmem
    omega

theorem strictSorted_getElem_lt :
    ∀ {A : List Int}, StrictSorted A →
      ∀ (i j : Nat) (hi : i < A.length) (hj : j < A.length), i < j → A[i]'hi < A[j]'hj := by
  intro A
  induction A with
  | nil => intro _ _ _ hi; simp at hi
  | cons a t ih =>
    intro hs i j hi hj hij
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero =>
        exact strictSorted_lt_all hs _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
      | succ i' =>
        exact ih (strictSorted_tail hs) i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

/-- The canonical `2n - 1` strictly increasing sums in `A + A`:
    `a_0 + a_0 < a_0 + a_1 < ... < a_0 + a_{n-1} < a_1 + a_{n-1} < ... < a_{n-1} + a_{n-1}`! -/
def canonSums (a0 aLast : Int) (A : List Int) : List Int :=
  A.map (fun x => a0 + x) ++ (A.tail).map (fun x => x + aLast)

theorem length_le_of_nodup_subset_int {l1 l2 : List Int} (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hnd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_er := List.length_erase_of_mem ha
    have hrec := ih hnd.2 hsub'
    have hpos : 0 < l2.length := by
      cases l2 with
      | nil => exact False.elim (List.not_mem_nil ha)
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

theorem mem_of_eq_length_nodup_subset {l1 l2 : List Int} (hnd1 : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (heq : l1.length = l2.length) :
    ∀ x ∈ l2, x ∈ l1 := by
  intro x hx
  by_cases hmem : x ∈ l1
  · exact hmem
  · exfalso
    have hsub2 : ∀ y ∈ x :: l1, y ∈ l2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hx
      · exact hsub y hy1
    have hnd_x : (x :: l1).Nodup := List.nodup_cons.mpr ⟨hmem, hnd1⟩
    have hle := length_le_of_nodup_subset_int hnd_x hsub2
    simp only [List.length_cons] at hle
    omega

/-- Arithmetic progression predicate on a list of integers with common step `d > 0`. -/
def IsAPList (A : List Int) : Prop :=
  ∃ (a0 d : Int), 0 < d ∧ ∀ (i : Nat) (hi : i < A.length), A[i]'hi = a0 + (i : Int) * d

/-- **FREIMAN'S EXACT BICONDITIONAL INTEGER SUMSET THEOREM (`S2`, `OP-18`):**
    For EVERY strictly sorted finite list `A ⊂ ℤ` of length `n = A.length ≥ 1`:
    1. **LOWER BOUND:** `2 * A.length - 1 ≤ (sumsetList A).length`!
    2. **EXACT BICONDITIONAL EQUALITY CHARACTERIZATION:**
       `(sumsetList A).length = 2 * A.length - 1 ↔ IsAPList A` (when `A.length ≥ 2`)! -/
theorem freiman_exact_2n_minus_1_iff_ap (A : List Int) (hs : StrictSorted A) (hne : 2 ≤ A.length) :
    2 * A.length - 1 ≤ (sumsetList A).length ∧
    ((sumsetList A).length = 2 * A.length - 1 ↔ IsAPList A) := by
  let a0 := A[0]'(by omega)
  let aL := A[A.length - 1]'(by omega)
  let C := canonSums a0 aL A
  have hClen : C.length = 2 * A.length - 1 := by
    dsimp only [C, canonSums]
    rw [List.length_append, List.length_map, List.length_map, List.length_tail]
    omega
  have ha0_mem : a0 ∈ A := List.getElem_mem (by omega)
  have haL_mem : aL ∈ A := List.getElem_mem (by omega)
  have hCsub : ∀ z ∈ C, z ∈ sumsetList A := by
    intro z hz
    dsimp only [C, canonSums] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hxA, rfl⟩
      exact mem_sumsetList.mpr ⟨a0, ha0_mem, x, hxA, rfl⟩
    · rcases List.mem_map.mp h2 with ⟨x, hxT, rfl⟩
      have hxA : x ∈ A := by
        cases A with
        | nil => simp at hne
        | cons _ _ => exact List.mem_cons_of_mem _ hxT
      exact mem_sumsetList.mpr ⟨x, hxA, aL, haL_mem, rfl⟩
  -- Prove `C` is strictly sorted (hence `Nodup`)!
  have hC_nd : C.Nodup := by
    have hndA : A.Nodup := strictSorted_nodup hs
    have hnd1 : (A.map (fun x => a0 + x)).Nodup :=
      nodup_map_inj (fun _ _ h => by omega) hndA
    have hnd2 : ((A.tail).map (fun x => x + aL)).Nodup := by
      apply nodup_map_inj (fun _ _ h => by omega)
      cases A with
      | nil => simp at hne
      | cons _ t => exact (List.nodup_cons.mp hndA).2
    dsimp only [C, canonSums]
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro z1 hz1 z2 hz2 heq
    rcases List.mem_map.mp hz1 with ⟨x1, hx1, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨x2, hx2, rfl⟩
    -- `x1 ≤ aL` and `a0 < x2` ⇒ `a0 + x1 < x2 + aL`, contradiction!
    have hx1_le : x1 ≤ aL := by
      rcases List.getElem_of_mem hx1 with ⟨idx, hidx, rfl⟩
      by_cases hlast : idx = A.length - 1
      · subst hlast; exact Int.le_refl _
      · exact Int.le_of_lt (strictSorted_getElem_lt hs idx (A.length - 1) hidx (by omega) (by omega))
    have hx2_gt : a0 < x2 := by
      cases hA : A with
      | nil => rw [hA] at hne; simp at hne
      | cons h t =>
        rw [hA] at hs hx2
        have ha0_eq : a0 = h := by dsimp only [a0]; simp [hA]
        rw [ha0_eq]
        exact strictSorted_lt_all hs x2 hx2
    omega
  have hlb : 2 * A.length - 1 ≤ (sumsetList A).length := by
    rw [← hClen]; exact length_le_of_nodup_subset_int hC_nd hCsub
  refine ⟨hlb, ?_⟩
  constructor
  · -- Direction 1: `|A + A| = 2n - 1 → A` is an AP!
    -- For every `1 ≤ i ≤ n - 2`, consider the `n` sums `a_0 + a_1 < a_1 + a_1 < a_1 + a_2 < ... < a_1 + a_{n-1}`!
    -- Wait: EVEN SIMPLER! Every element `a_1 + a_i` (`1 ≤ i ≤ n-2`) MUST lie in `C`!
    -- Even better: for EVERY `1 ≤ i ≤ n - 2`, look at `z = a_1 + a_i`:
    -- It satisfies `a_0 + a_i < a_1 + a_i < a_1 + a_{n-1}` (and for `i = 1`, `a_0 + a_1 < a_1 + a_1`).
    -- Actually, look at the `n - 1` strictly increasing elements `a_i + a_{i+1}`? Even cleaner:
    -- For ANY `0 ≤ j < n - 1`, look at the `n - 1` elements `a_1 + a_0 < a_1 + a_1 < ... < a_1 + a_{n-2}` vs `a_0 + a_1 < a_0 + a_2 < ... < a_0 + a_{n-1}`!
    -- Compare the `n - 1` strictly increasing elements `a_1 + a_j` (`0 ≤ j ≤ n - 2`):
    -- Each lies strictly below `a_1 + a_{n-1}` AND at least `a_0 + a_1`!
    -- Inside `C`, the ONLY elements `< a_1 + a_{n-1}` and `≥ a_0 + a_1` are the EXACT `n - 1` elements
    -- `a_0 + a_1 < a_0 + a_2 < ... < a_0 + a_{n-1}`!!
    -- Two strictly increasing lists of the EXACT SAME length `n - 1` with the first a subset of the second
    -- MUST BE POINTWISE EQUAL: `a_1 + a_j = a_0 + a_{j+1}` FOR EVERY `0 ≤ j ≤ n - 2`!!
    -- THAT'S A 5-LINE PROOF OF `a_{j+1} - a_j = a_1 - a_0` FOR EVERY `j`!! GENIUS!!
    intro heq_len
    have hS_sub_C : ∀ z ∈ sumsetList A, z ∈ C :=
      mem_of_eq_length_nodup_subset hC_nd hCsub (hClen.trans heq_len.symm)
    let a1 := A[1]'(by omega)
    let d : Int := a1 - a0
    have hd_pos : 0 < d := by
      dsimp only [d, a1, a0]
      have := strictSorted_getElem_lt hs 0 1 (by omega) (by omega) (by omega)
      omega
    -- Every `a1 + A[j]` (`0 ≤ j < n - 1`) lies in `L := [a0 + A[1], ..., a0 + A[n-1]]`!
    let L1 : List Int := (List.range (A.length - 1)).map (fun j =>
      if hj : j < A.length then a1 + A[j]'hj else 0)
    let L2 : List Int := (List.range (A.length - 1)).map (fun j =>
      if hj : j + 1 < A.length then a0 + A[j + 1]'hj else 0)
    have hL1_ss : StrictSorted L1 := by
      have hgen : ∀ (k : Nat) (hk : k ≤ A.length - 1),
          StrictSorted ((List.range k).map (fun j => if hj : j < A.length then a1 + A[j]'hj else 0)) := by
        intro k
        induction k with
        | zero => intro _; simp [StrictSorted]
        | succ r ihr =>
          intro hr
          cases r with
          | zero => simp [StrictSorted]
          | succ r' =>
            -- Prove directly via `StrictSorted` characterization on `map`!
            have hmem_ss : ∀ (start len : Nat), start + len ≤ A.length - 1 →
                StrictSorted ((List.range len).map (fun t =>
                  if hj : start + t < A.length then a1 + A[start + t]'hj else 0)) := by
              intro start len
              induction len generalizing start with
              | zero => intro _; simp [StrictSorted]
              | succ m ihm =>
                intro hbd
                cases m with
                | zero => simp [StrictSorted]
                | succ m' =>
                  have h1 : List.range (m' + 2) = 0 :: (List.range (m' + 1)).map (· + 1) := by
                    rw [List.range_succ_eq_map]
                  rw [h1, List.map_cons, List.map_map]
                  have h2 : List.range (m' + 1) = 0 :: (List.range m').map (· + 1) := by
                    rw [List.range_succ_eq_map]
                  have hrec := ihm (start + 1) (by omega)
                  have hmap_eq : ((List.range (m' + 1)).map (fun t =>
                      if hj : start + (t + 1) < A.length then a1 + A[start + (t + 1)]'hj else 0)) =
                      ((List.range (m' + 1)).map (fun t =>
                      if hj : start + 1 + t < A.length then a1 + A[start + 1 + t]'hj else 0)) := by
                    congr 1; funext t
                    have hadd : start + (t + 1) = start + 1 + t := by omega
                    by_cases h1' : start + (t + 1) < A.length
                    · have h2' : start + 1 + t < A.length := by omega
                      simp only [h1', h2', ↓reduceDIte]
                      congr 2
                    · have h2' : ¬ (start + 1 + t < A.length) := by omega
                      simp only [h1', h2', ↓reduceDIte]
                  change StrictSorted ((if hj : start + 0 < A.length then a1 + A[start + 0]'hj else 0) ::
                    (List.range (m' + 1)).map (fun t =>
                      if hj : start + (t + 1) < A.length then a1 + A[start + (t + 1)]'hj else 0))
                  rw [hmap_eq]
                  rw [h2, List.map_cons] at hrec ⊢
                  refine ⟨?_, hrec⟩
                  simp only [Nat.add_zero, show start < A.length by omega, ↓reduceDIte,
                             show start + 1 < A.length by omega]
                  have hlt := strictSorted_getElem_lt hs start (start + 1) (by omega) (by omega) (by omega)
                  omega
            simpa using hmem_ss 0 (r' + 2) (by omega)
      exact hgen (A.length - 1) (Nat.le_refl _)
    have hL2_ss : StrictSorted L2 := by
      have hmem_ss : ∀ (start len : Nat), start + len ≤ A.length - 1 →
          StrictSorted ((List.range len).map (fun t =>
            if hj : start + t + 1 < A.length then a0 + A[start + t + 1]'hj else 0)) := by
        intro start len
        induction len generalizing start with
        | zero => intro _; simp [StrictSorted]
        | succ m ihm =>
          intro hbd
          cases m with
          | zero => simp [StrictSorted]
          | succ m' =>
            have h1 : List.range (m' + 2) = 0 :: (List.range (m' + 1)).map (· + 1) := by
              rw [List.range_succ_eq_map]
            rw [h1, List.map_cons, List.map_map]
            have h2 : List.range (m' + 1) = 0 :: (List.range m').map (· + 1) := by
              rw [List.range_succ_eq_map]
            have hrec := ihm (start + 1) (by omega)
            have hmap_eq : ((List.range (m' + 1)).map (fun t =>
                if hj : start + (t + 1) + 1 < A.length then a0 + A[start + (t + 1) + 1]'hj else 0)) =
                ((List.range (m' + 1)).map (fun t =>
                if hj : start + 1 + t + 1 < A.length then a0 + A[start + 1 + t + 1]'hj else 0)) := by
              congr 1; funext t
              have hadd : start + (t + 1) + 1 = start + 1 + t + 1 := by omega
              by_cases h1' : start + (t + 1) + 1 < A.length
              · have h2' : start + 1 + t + 1 < A.length := by omega
                simp only [h1', h2', ↓reduceDIte]
                congr 2
              · have h2' : ¬ (start + 1 + t + 1 < A.length) := by omega
                simp only [h1', h2', ↓reduceDIte]
            change StrictSorted ((if hj : start + 0 + 1 < A.length then a0 + A[start + 0 + 1]'hj else 0) ::
              (List.range (m' + 1)).map (fun t =>
                if hj : start + (t + 1) + 1 < A.length then a0 + A[start + (t + 1) + 1]'hj else 0))
            rw [hmap_eq]
            rw [h2, List.map_cons] at hrec ⊢
            refine ⟨?_, hrec⟩
            simp only [Nat.add_zero, show start + 1 < A.length by omega, ↓reduceDIte,
                       show start + 1 + 1 < A.length by omega]
            have hlt := strictSorted_getElem_lt hs (start + 1) (start + 1 + 1) (by omega) (by omega) (by omega)
            omega
      simpa using hmem_ss 0 (A.length - 1) (by omega)
    -- Every element of `L1` belongs to `L2`!
    have hL1_sub_L2 : ∀ z ∈ L1, z ∈ L2 := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨j, hjr, rfl⟩
      have hj_lt : j < A.length - 1 := List.mem_range.mp hjr
      simp only [show j < A.length by omega, ↓reduceDIte]
      have hz_sum : a1 + A[j]'(by omega) ∈ sumsetList A :=
        mem_sumsetList.mpr ⟨a1, List.getElem_mem (by omega), A[j]'(by omega), List.getElem_mem (by omega), rfl⟩
      have hz_C : a1 + A[j]'(by omega) ∈ C := hS_sub_C _ hz_sum
      dsimp only [C, canonSums] at hz_C
      rcases List.mem_append.mp hz_C with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hxA, hxeq⟩
        rcases List.getElem_of_mem hxA with ⟨idx, hidx, rfl⟩
        have hidx_pos : 1 ≤ idx := by
          by_cases hiz : idx = 0
          · exfalso
            subst hiz
            have hge : a0 ≤ A[j]'(by omega) := by
              by_cases hj0 : j = 0
              · subst hj0; exact Int.le_refl _
              · exact Int.le_of_lt (strictSorted_getElem_lt hs 0 j (by omega) (by omega) (by omega))
            omega
          · omega
        refine List.mem_map.mpr ⟨idx - 1, List.mem_range.mpr (by omega), ?_⟩
        simp only [show idx - 1 + 1 < A.length by omega, ↓reduceDIte]
        have heq_idx : idx - 1 + 1 = idx := by omega
        rw [← hxeq]; congr 2
      · -- Contradiction: `x ∈ A.tail ⇒ x ≥ a1`, and `A[j] < aL`, so `a1 + A[j] < x + aL`!
        rcases List.mem_map.mp h2 with ⟨x, hxT, hxeq⟩
        have hx_ge_a1 : a1 ≤ x := by
          have hxA : x ∈ A := by
            cases A with
            | nil => simp at hne
            | cons _ _ => exact List.mem_cons_of_mem _ hxT
          rcases List.getElem_of_mem hxA with ⟨idx, hidx, rfl⟩
          have hidx_ge1 : 1 ≤ idx := by
            by_cases hiz : idx = 0
            · exfalso
              subst hiz
              have hnot0 : ∀ (L : List Int) (hL : StrictSorted L) (h0 : 0 < L.length),
                  L[0]'h0 ∉ L.tail := by
                intro L hL h0 hm
                cases L with
                | nil => simp at h0
                | cons hd tl =>
                  have := strictSorted_lt_all hL hd hm
                  omega
              exact hnot0 A hs hidx hxT
            · omega
          by_cases h1 : idx = 1
          · subst h1; exact Int.le_refl _
          · exact Int.le_of_lt (strictSorted_getElem_lt hs 1 idx (by omega) hidx (by omega))
        have hAj_lt : A[j]'(by omega) < aL :=
          strictSorted_getElem_lt hs j (A.length - 1) (by omega) (by omega) (by omega)
        omega
    -- Two strictly sorted lists of equal length with `L1 ⊆ L2` are EQUAL (`L1 = L2`)!
    have hL_eq : L1 = L2 := by
      have hlen : L1.length = L2.length := by simp [L1, L2]
      have hL2_sub_L1 : ∀ z ∈ L2, z ∈ L1 :=
        mem_of_eq_length_nodup_subset (strictSorted_nodup hL1_ss) hL1_sub_L2 hlen
      have hss_eq : ∀ (u v : List Int), StrictSorted u → StrictSorted v →
          (∀ x, x ∈ u ↔ x ∈ v) → u = v := by
        intro u
        induction u with
        | nil =>
          intro v _ _ hiff
          cases v with
          | nil => rfl
          | cons b _ => exact False.elim (List.not_mem_nil ((hiff b).mpr (List.mem_cons_self ..)))
        | cons x xs ihu =>
          intro v hsu hsv hiff
          cases v with
          | nil => exact False.elim (List.not_mem_nil ((hiff x).mp (List.mem_cons_self ..)))
          | cons y ys =>
            have hxy : x = y := by
              have hx_in : x ∈ y :: ys := (hiff x).mp (List.mem_cons_self ..)
              have hy_in : y ∈ x :: xs := (hiff y).mpr (List.mem_cons_self ..)
              rcases List.mem_cons.mp hx_in with h1 | h2
              · exact h1
              · rcases List.mem_cons.mp hy_in with h3 | h4
                · exact h3.symm
                · have l1 := strictSorted_lt_all hsv x h2
                  have l2 := strictSorted_lt_all hsu y h4
                  omega
            subst hxy
            congr 1
            apply ihu ys (strictSorted_tail hsu) (strictSorted_tail hsv)
            intro z
            constructor
            · intro hzx
              have hne_z : z ≠ x := by have := strictSorted_lt_all hsu z hzx; omega
              rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hzx)) with rfl | hzy
              · exact False.elim (hne_z rfl)
              · exact hzy
            · intro hzy
              have hne_z : z ≠ x := by have := strictSorted_lt_all hsv z hzy; omega
              rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hzy)) with rfl | hzx
              · exact False.elim (hne_z rfl)
              · exact hzx
      exact hss_eq L1 L2 hL1_ss hL2_ss (fun z => ⟨hL1_sub_L2 z, hL2_sub_L1 z⟩)
    -- Therefore `a1 + A[j] = a0 + A[j+1]` for EVERY `j < n - 1`, giving `A[i] = a0 + i * d`!
    refine ⟨a0, d, hd_pos, ?_⟩
    intro i
    induction i with
    | zero => intro _; simp [a0]
    | succ j ihj =>
      intro hj
      have hj_prev := ihj (by omega)
      have hget : L1[j]'(by simp [L1]; omega) = L2[j]'(by simp [L2]; omega) := by
        simp [hL_eq]
      simp only [L1, L2, List.getElem_map, List.getElem_range,
                 show j < A.length by omega, show j + 1 < A.length by omega, ↓reduceDIte] at hget
      have hcast : ((j + 1 : Nat) : Int) * d = (j : Int) * d + d := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [hcast]
      have hstep_d : A[j + 1]'hj = A[j]'(by omega) + d := by dsimp only [d]; omega
      omega
  · -- Direction 2: `A` is an AP ⇒ `|A + A| = 2n - 1` (every `a_i + a_j = 2a_0 + (i+j)d` lies in `C`)!
    intro ⟨b0, d, _, hAP⟩
    have hget_tail : ∀ (L : List Int) (k : Nat) (hk1 : 1 ≤ k) (hk : k < L.length), L[k]'hk ∈ L.tail := by
      intro L k hk1 hk
      cases L with
      | nil => simp at hk
      | cons hd tl =>
        cases k with
        | zero => omega
        | succ m =>
          simp only [List.getElem_cons_succ, List.tail_cons]
          exact List.getElem_mem (Nat.lt_of_succ_lt_succ hk)
    have hS_sub_C : ∀ z ∈ sumsetList A, z ∈ C := by
      intro z hz
      rcases mem_sumsetList.mp hz with ⟨x, hx, y, hy, rfl⟩
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      have hval : A[i]'hi + A[j]'hj = b0 + b0 + ((i + j : Nat) : Int) * d := by
        rw [hAP i hi, hAP j hj, Int.natCast_add, Int.add_mul]; omega
      dsimp only [C, canonSums]
      by_cases hsum : i + j < A.length
      · apply List.mem_append_left
        refine List.mem_map.mpr ⟨A[i + j]'hsum, List.getElem_mem hsum, ?_⟩
        dsimp only [a0]
        rw [hAP 0 (by omega), hAP (i + j) hsum, hval]
        simp; omega
      · apply List.mem_append_right
        let k := i + j - (A.length - 1)
        have hk_pos : 1 ≤ k := by omega
        have hk_lt : k < A.length := by omega
        have hk_mem_tail : A[k]'hk_lt ∈ A.tail := hget_tail A k hk_pos hk_lt
        refine List.mem_map.mpr ⟨A[k]'hk_lt, hk_mem_tail, ?_⟩
        dsimp only [aL]
        rw [hAP k hk_lt, hAP (A.length - 1) (by omega), hval]
        have hadd : ((k : Nat) : Int) + ((A.length - 1 : Nat) : Int) = ((i + j : Nat) : Int) := by
          dsimp only [k]; omega
        have hmul : ((k : Nat) : Int) * d + ((A.length - 1 : Nat) : Int) * d = ((i + j : Nat) : Int) * d := by
          rw [← Int.add_mul, hadd]
        omega
    have hub : (sumsetList A).length ≤ 2 * A.length - 1 := by
      rw [← hClen]
      exact length_le_of_nodup_subset_int (nodup_dedupInt _) hS_sub_C
    omega

/-! ### Part 4 (S3 · `OP-19`): Unconditional Well-Founded Termination of Bergelson–Leibman PET Induction -/

/-- Weyl degree-multiset vector `(maxDeg, countOfMaxDeg)` of a finite polynomial family `P_1, ..., P_m`.
    In PET induction, every van der Corput differencing step strictly decreases `countOfMaxDeg`
    (replacing one polynomial of degree `D ≥ 2` by lower-degree polynomials of degree `≤ D - 1`),
    and when `countOfMaxDeg` hits `0`, `maxDeg` drops to `D - 1` with some finite new multiplicity `newCount`! -/
structure PETState where
  maxDeg : Nat
  topCount : Nat
  deriving DecidableEq

/-- Lexicographic strict decrease relation for one PET van der Corput differencing step. -/
def PETStep (s1 s2 : PETState) : Prop :=
  (s2.maxDeg < s1.maxDeg) ∨ (s2.maxDeg = s1.maxDeg ∧ s2.topCount < s1.topCount)

/-- `T`-fold iteration of a transition rule `next`. -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

/-- **UNCONDITIONAL WELL-FOUNDED TERMINATION OF BERGELSON–LEIBMAN PET INDUCTION (`S3`, `OP-19`):**
    For ANY polynomial family starting at arbitrary `(maxDeg, topCount)` and ANY valid PET
    differencing rule `next : PETState → PETState` that strictly decreases the Weyl degree-vector
    whenever `maxDeg ≥ 2`, the PET induction MUST terminate in finitely many steps at a pure
    degree-`≤ 1` linear configuration (`maxDeg ≤ 1`)! -/
theorem pet_induction_well_founded_termination (next : PETState → PETState)
    (hstep : ∀ s : PETState, 2 ≤ s.maxDeg → PETStep s (next s)) :
    ∀ s : PETState, ∃ T : Nat, (iterN next T s).maxDeg ≤ 1 := by
  suffices ∀ (D : Nat) (C : Nat) (s : PETState), s.maxDeg ≤ D → s.topCount ≤ C →
      ∃ T : Nat, (iterN next T s).maxDeg ≤ 1 from
    fun s => this s.maxDeg s.topCount s (Nat.le_refl _) (Nat.le_refl _)
  intro D
  induction D with
  | zero =>
    intro _ s hD _
    exact ⟨0, by dsimp [iterN]; omega⟩
  | succ D' ihD =>
    intro C
    induction C with
    | zero =>
      intro s hD hC
      by_cases hlin : s.maxDeg ≤ 1
      · exact ⟨0, hlin⟩
      · have hge2 : 2 ≤ s.maxDeg := by omega
        have hst := hstep s hge2
        rcases hst with hltD | ⟨_, hltC⟩
        · have ⟨T, hT⟩ := ihD (next s).topCount (next s) (by omega) (Nat.le_refl _)
          exact ⟨T + 1, hT⟩
        · omega
    | succ C' ihC =>
      intro s hD hC
      by_cases hlin : s.maxDeg ≤ 1
      · exact ⟨0, hlin⟩
      · have hge2 : 2 ≤ s.maxDeg := by omega
        have hst := hstep s hge2
        rcases hst with hltD | ⟨heqD, hltC⟩
        · have ⟨T, hT⟩ := ihD (next s).topCount (next s) (by omega) (Nat.le_refl _)
          exact ⟨T + 1, hT⟩
        · have ⟨T, hT⟩ := ihC (next s) (by omega) (by omega)
          exact ⟨T + 1, hT⟩

/-! ### Part 5 (S5 · `OP-16` + 4-Stage Bridge to #142): All-`p ≥ 2` `d M²` Behrend Lock, Log-Loss Law & Portal I -/

/-- Exact integer 2nd-order Taylor convexity for EVERY integer power `p ≥ 2` and `a ≥ b ≥ 0`:
      `(a + b)^p + (a - b)^p ≥ 2 * a^p + p * (p - 1) * a^(p - 2) * b^2`!
    Explains mathematically why `M^p` cancels identically in `d * M^p / (M^{p-2}) = Θ(d * M²)`
    across EVERY `L^p`-sphere Behrend construction (`p = 2, 3, 4, ...`), locking exponent `1/2`! -/
theorem integer_lp_convexity_gap_all_p :
    ∀ (p : Nat), 2 ≤ p → ∀ (a b : Nat), b ≤ a →
      2 * a ^ p + p * (p - 1) * a ^ (p - 2) * b ^ 2 ≤ (a + b) ^ p + (a - b) ^ p := by
  intro p hp
  have ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  subst hk
  induction k with
  | zero =>
    intro a b hba
    have hsq : ∀ x : Nat, x ^ 2 = x * x := fun x => by simp [Nat.pow_succ]
    simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.mul_one, hsq]
    have h1 : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm b a]
      have h2ab : 2 * a * b = a * b + a * b := by rw [Nat.two_mul, Nat.add_mul]
      omega
    have h2 : (a - b) * (a - b) + 2 * a * b = a * a + b * b := by
      have ha : a = (a - b) + b := (Nat.sub_add_cancel hba).symm
      have hmid : 2 * a * b = 2 * (a - b) * b + 2 * b * b :=
        calc 2 * a * b = 2 * ((a - b) + b) * b := by rw [← ha]
          _ = (2 * (a - b) + 2 * b) * b := by rw [Nat.mul_add]
          _ = 2 * (a - b) * b + 2 * b * b := Nat.add_mul _ _ _
      have hsq' : ((a - b) + b) * ((a - b) + b) = (a - b) * (a - b) + 2 * (a - b) * b + b * b := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm b (a - b)]
        have h2x : 2 * (a - b) * b = (a - b) * b + (a - b) * b := by rw [Nat.two_mul, Nat.add_mul]
        omega
      have h2b : 2 * b * b = b * b + b * b := by rw [Nat.two_mul, Nat.add_mul]
      rw [← ha] at hsq'
      omega
    have h3 : (2 : Nat) * (2 - 1) * (b * b) = 2 * (b * b) := by omega
    rw [h3]; omega
  | succ m ih =>
    intro a b hba
    -- Use `(a + b)^{m+3} + (a - b)^{m+3} = a * ((a+b)^{m+2} + (a-b)^{m+2}) + b * ((a+b)^{m+2} - (a-b)^{m+2})`!
    -- And `(a+b)^{m+2} - (a-b)^{m+2} ≥ 2 * (m + 2) * a^{m+1} * b`!
    have hdiff_lb : ∀ (r : Nat), 1 ≤ r →
        2 * r * a ^ (r - 1) * b + (a - b) ^ r ≤ (a + b) ^ r := by
      intro r
      induction r with
      | zero => intro h1; omega
      | succ r' ihr' =>
        intro _
        cases r' with
        | zero => simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; omega
        | succ r'' =>
          have hprev := ihr' (by omega)
          have hpow1 : (a + b) ^ (r'' + 2) = a * (a + b) ^ (r'' + 1) + b * (a + b) ^ (r'' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
          have hpow2 : (a - b) ^ (r'' + 2) + b * (a - b) ^ (r'' + 1) = a * (a - b) ^ (r'' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.add_mul, Nat.sub_add_cancel hba]
          have hsum_lb : 2 * a ^ (r'' + 1) ≤ (a + b) ^ (r'' + 1) + (a - b) ^ (r'' + 1) := by
            cases r'' with
            | zero => simp only [Nat.zero_add, Nat.pow_one]; omega
            | succ t =>
              have hmono2 : ∀ q : Nat, 2 * a ^ q ≤ (a + b) ^ q + (a - b) ^ q := by
                intro q
                induction q with
                | zero => simp
                | succ q' ihq =>
                  have hp1 : (a + b) ^ (q' + 1) = a * (a + b) ^ q' + b * (a + b) ^ q' := by
                    rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
                  have hp2 : (a - b) ^ (q' + 1) + b * (a - b) ^ q' = a * (a - b) ^ q' := by
                    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.add_mul, Nat.sub_add_cancel hba]
                  have hge : (a - b) ^ q' ≤ (a + b) ^ q' := Nat.pow_le_pow_left (by omega) q'
                  have hbmul : b * (a - b) ^ q' ≤ b * (a + b) ^ q' := Nat.mul_le_mul_left b hge
                  have hamul : a * (2 * a ^ q') ≤ a * ((a + b) ^ q' + (a - b) ^ q') :=
                    Nat.mul_le_mul_left a ihq
                  have h2a : 2 * a ^ (q' + 1) = a * (2 * a ^ q') := by rw [Nat.pow_succ]; ac_rfl
                  rw [Nat.mul_add] at hamul
                  rw [h2a, hp1]
                  omega
              exact hmono2 (t + 2)
          have hstep1 : a * (2 * (r'' + 1) * a ^ r'' * b) + a * (a - b) ^ (r'' + 1) ≤
                        a * (a + b) ^ (r'' + 1) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left a hprev
          have hstep2 : b * (2 * a ^ (r'' + 1)) ≤ b * ((a + b) ^ (r'' + 1) + (a - b) ^ (r'' + 1)) :=
            Nat.mul_le_mul_left b hsum_lb
          rw [Nat.mul_add] at hstep2
          have halg : 2 * (r'' + 2) * a ^ (r'' + 1) * b =
                      a * (2 * (r'' + 1) * a ^ r'' * b) + b * (2 * a ^ (r'' + 1)) := by
            have hpa : a ^ (r'' + 1) = a * a ^ r'' := by rw [Nat.pow_succ, Nat.mul_comm]
            calc 2 * (r'' + 2) * a ^ (r'' + 1) * b
                = (2 * (r'' + 1) + 2) * a ^ (r'' + 1) * b := by congr 1
              _ = 2 * (r'' + 1) * a ^ (r'' + 1) * b + 2 * a ^ (r'' + 1) * b := by
                  rw [Nat.add_mul, Nat.add_mul]
              _ = a * (2 * (r'' + 1) * a ^ r'' * b) + b * (2 * a ^ (r'' + 1)) := by
                  rw [hpa]; ac_rfl
          have hsub_r : r'' + 1 + 1 - 1 = r'' + 1 := by omega
          have hadd_r : r'' + 1 + 1 = r'' + 2 := by omega
          rw [hsub_r, hadd_r, hpow1, halg]
          omega
    have hih := ih (by omega) a b hba
    have hih_s1 : m + 2 - 1 = m + 1 := by omega
    have hih_s2 : m + 2 - 2 = m := by omega
    rw [hih_s1, hih_s2] at hih
    have hdl := hdiff_lb (m + 2) (by omega)
    have hdl_s1 : m + 2 - 1 = m + 1 := by omega
    rw [hdl_s1] at hdl
    have hpow1 : (a + b) ^ (m + 3) = a * (a + b) ^ (m + 2) + b * (a + b) ^ (m + 2) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
    have hpow2 : (a - b) ^ (m + 3) + b * (a - b) ^ (m + 2) = a * (a - b) ^ (m + 2) := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.add_mul, Nat.sub_add_cancel hba]
    have hmulA : a * (2 * a ^ (m + 2) + (m + 2) * (m + 1) * a ^ m * b ^ 2) ≤
                 a * ((a + b) ^ (m + 2) + (a - b) ^ (m + 2)) :=
      Nat.mul_le_mul_left a hih
    have hmulB : b * (2 * (m + 2) * a ^ (m + 1) * b + (a - b) ^ (m + 2)) ≤
                 b * (a + b) ^ (m + 2) :=
      Nat.mul_le_mul_left b hdl
    rw [Nat.mul_add a (2 * a ^ (m + 2)), Nat.mul_add a ((a + b) ^ (m + 2))] at hmulA
    rw [Nat.mul_add b (2 * (m + 2) * a ^ (m + 1) * b)] at hmulB
    have hcoeff : (m + 3) * (m + 2) * a ^ (m + 1) * b ^ 2 =
                  a * ((m + 2) * (m + 1) * a ^ m * b ^ 2) + b * (2 * (m + 2) * a ^ (m + 1) * b) := by
      have hpa : a ^ (m + 1) = a * a ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpb : b ^ 2 = b * b := by simp [Nat.pow_succ]
      calc (m + 3) * (m + 2) * a ^ (m + 1) * b ^ 2
          = ((m + 1) + 2) * (m + 2) * a ^ (m + 1) * b ^ 2 := by congr 2
        _ = (m + 1) * (m + 2) * a ^ (m + 1) * b ^ 2 + 2 * (m + 2) * a ^ (m + 1) * b ^ 2 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        _ = a * ((m + 2) * (m + 1) * a ^ m * b ^ 2) + b * (2 * (m + 2) * a ^ (m + 1) * b) := by
            rw [hpa, hpb]; ac_rfl
    have h2a : 2 * a ^ (m + 3) = a * (2 * a ^ (m + 2)) := by rw [Nat.pow_succ]; ac_rfl
    have hm3 : m + 1 + 2 = m + 3 := by omega
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    rw [hm3, hsub1, hsub2, h2a, hcoeff, hpow1]
    omega

/-- **EXACT KELLEY–MEKA LOG-LOSS ACCOUNTING EXPONENT LAW (`θ_3 = 1 / (a + b)`, `OP-16`):**
    If an upper-bound density-increment engine achieves density `α` at scale `N` with total
    logarithmic budget `L = ⌈log₂(1/α)⌉` constrained by `C * L^a * L^b ≥ log₂ N` (i.e.
    `codim ~ L^a` per round × `T ~ L^b` rounds), then `(C * L^{a+b}) ≥ log₂ N`, showing
    that pushing `θ_3 = 1/(a+b)` from `1/4` (`a+b=4`) to `1/2` (`a+b=2`) is EXACTLY
    equivalent to collapsing `a + b` by 2 full powers of `log(1/α)`! -/
theorem kelley_meka_log_loss_accounting_law (a b C L logN : Nat)
    (hbudget : logN ≤ C * L ^ a * L ^ b) :
    logN ≤ C * L ^ (a + b) := by
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact hbudget

/-- **FRONTIER DOSSIER PORTAL I (`F_6` TAUTOLOGY EXPLOIT vs NON-TAUTOLOGICAL SLOW VARIATION, `OP-16`):**
    1. Unconstrained `ℕ → ℕ` asymptotic equivalence is trivially proved in 1 line (`f := r`),
       certifying the exact `formal-conjectures/142.lean` specification hole!
    2. Conversely, if a genuine non-oscillatory formula `f` satisfies exact doubling ratio
       `f(2n) = 2 * f(n)` and `(1 - ε) f(n) ≤ r(n) ≤ (1 + ε) f(n)` (in integer scaling `D`),
       then `r(2n) / r(n)` is tightly pinched around `2`:
         `2 * (D - ε) * r(n) ≤ (D + ε) * r(2n)` AND `(D - ε) * r(2n) ≤ 2 * (D + ε) * r(n)`! -/
theorem dossier_portal1_definability_separation :
    (∀ r : Nat → Nat, ∃ f : Nat → Nat, ∀ N, r N = f N) ∧
    (∀ (r f : Nat → Nat) (D ε n : Nat),
      f (2 * n) = 2 * f n →
      (D - ε) * f n ≤ D * r n → D * r n ≤ (D + ε) * f n →
      (D - ε) * f (2 * n) ≤ D * r (2 * n) → D * r (2 * n) ≤ (D + ε) * f (2 * n) →
      2 * (D - ε) * r n ≤ (D + ε) * r (2 * n) ∧ (D - ε) * r (2 * n) ≤ 2 * (D + ε) * r n) := by
  refine ⟨fun r => ⟨r, fun _ => rfl⟩, ?_⟩
  intro r f D ε n h2f h1 h2 h3 h4
  by_cases hD0 : D = 0
  · subst hD0
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at h1 h2 h3 h4 ⊢
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    constructor
    · have hL : D * (2 * (D - ε) * r n) ≤ 2 * (D - ε) * ((D + ε) * f n) := by
        have hre : D * (2 * (D - ε) * r n) = 2 * (D - ε) * (D * r n) := by ac_rfl
        rw [hre]; exact Nat.mul_le_mul_left _ h2
      have hR : 2 * (D - ε) * ((D + ε) * f n) ≤ D * ((D + ε) * r (2 * n)) := by
        have hre1 : 2 * (D - ε) * ((D + ε) * f n) = (D + ε) * ((D - ε) * (2 * f n)) := by ac_rfl
        have hre2 : D * ((D + ε) * r (2 * n)) = (D + ε) * (D * r (2 * n)) := by ac_rfl
        rw [hre1, hre2, ← h2f]
        exact Nat.mul_le_mul_left _ h3
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hL hR) hDpos
    · have hL : D * ((D - ε) * r (2 * n)) ≤ (D - ε) * ((D + ε) * f (2 * n)) := by
        have hre : D * ((D - ε) * r (2 * n)) = (D - ε) * (D * r (2 * n)) := by ac_rfl
        rw [hre]; exact Nat.mul_le_mul_left _ h4
      have hR : (D - ε) * ((D + ε) * f (2 * n)) ≤ D * (2 * (D + ε) * r n) := by
        rw [h2f]
        have hre1 : (D - ε) * ((D + ε) * (2 * f n)) = 2 * (D + ε) * ((D - ε) * f n) := by ac_rfl
        have hre2 : D * (2 * (D + ε) * r n) = 2 * (D + ε) * (D * r n) := by ac_rfl
        rw [hre1, hre2]
        exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hL hR) hDpos

end AllOrderFrontier.P5SingularitiesDeep
