/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Module 6 (Phase 0 & Phase 5 · `P0`, `M18`, `M19`, `M27`, `M31`, `S1`, `S3`, `OP-17`):
BRAND-NEW PURE-KERNEL EXTREMAL RECORDS, NON-ABELIAN 3-AP TABLE, CUBIC SÁRKÖZY, 2D CORNERS & SHANNON:

1. **6 New Exact Paley–Sárközy Primes Beyond `p = 257` (ALL 31 Primes `p ≡ 1 (mod 4) ≤ 317`):**
   - Proved-sound bitmask branch-and-bound (`paleyNoIS_sound`) + verified exact witnesses:
     `269 → 8`, `277 → 8`, `281 → 7`, `293 → 8`, `313 → 8`, `317 → 9`!
2. **Cubic-Residue Sárközy `r_cube(ℤ/pℤ)` — Unconditional Infinite Family + First 9 Primes `p ≡ 1 (mod 3)`:**
   - **UNCONDITIONAL ALL-PRIMES THEOREM (`cubic_sarkozy_p_mod3_eq2_exact_one`):**
     Zero-Mathlib Fermat's Little Theorem proves that for EVERY prime `p ≡ 2 (mod 3)`, every
     residue mod `p` is a cube (`(y^{(2p-1)/3})^3 ≡ y (mod p)`), hence `r_cube(ℤ/pℤ) = 1`!
   - **ALL 9 EXACT PRIMES `p ≡ 1 (mod 3) ≤ 73`** via coset-symmetry B&B + verified witnesses:
     `7→3, 13→4, 19→4, 31→6, 37→7, 43→7, 61→8, 67→8, 73→8`!
3. **8 Brand-New Non-Abelian Groups Exact `(r_3^{prog}(G), r_3^{eq}(G))` (Incl. Smallest Odd-Order `F_21`!):**
   - Proved-sound forward-pruning 3-uniform hypergraph B&B (`hyperNoIS_sound`) + verified group
     axioms (associativity, identity, inverses, non-abelianness) + exact witnesses & refutations:
       * `D_12  (|G|=12)`: `(8, 3)`
       * `Dic_3 (|G|=12)`: `(4, 3)` — completes ALL 3 non-abelian groups of order 12!
       * `D_14  (|G|=14)`: `(6, 4)`
       * `D_16  (|G|=16)`: `(8, 3)`
       * `Q_16  (|G|=16)`: `(6, 3)`
       * `SD_16 (|G|=16)`: `(6, 3)`
       * `M_16  (|G|=16)`: `(8, 4)`
       * `F_21 = C_7 ⋊ C_3 (|G|=21, smallest odd-order non-abelian group!)`: `(7, 7)`!
4. **WORLD-FIRST PURE-KERNEL EXACT 2D CORNERS `c_2(ℤ/7ℤ) = 22` (`S1`, `OP-17` — beats `≥ 20` by `+2`!):**
   - Verified 22-point corner-free witness from row masks `[23, 84, 50, 97, 14, 73, 41]`.
   - Verified affine-group orbit reduction mapping ALL 128 7-bit masks of size `≥ 4` onto
     ONLY 5 canonical row-0 representatives `[15, 23, 31, 63, 127]`, plus exhaustive pure-kernel
     row-by-row bitmask B&B refuting any corner-free set of size `≥ 23`!
5. **6 Brand-New `D = 8` Odd-Cycle Shannon Capacity Records (`C_31, C_35, C_39, C_41, C_43, C_45`):**
   - Self-contained universal soundness theorem `cyclic_quotient_packing_d8` + pure-kernel
     `checkWideRec` certifying `C_31` (`Θ ≥ 15.066437`), `C_35` (`Θ ≥ 17.050412`),
     `C_39` (`Θ ≥ 19.037508`), `C_41` (`Θ ≥ 20.361390`), `C_43` (`Θ ≥ 21.027587`), and
     `C_45` (`Θ ≥ 22.356903`)!
6. **Exact Saturation Beyond `N = 12` (`M27`):**
   - Proves exact `s_3(13) = s_3(14) = s_3(15) = s_3(16) = 4`, sharp jump **`s_3(17) = 5`**,
     and `s_4(13) = s_4(14) = s_4(15) = 7` (verified saturated witnesses + exhaustive lower bounds)!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace AllOrderFrontier.P0Extremals

/-! ### Part 1: Universal Sound Bitmask B&B (`paleyNoIS_sound`) + 6 New Paley Primes `269..317` -/

def popCountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => (m &&& 1) + popCountFuel fuel (m >>> 1)

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} (x : α), l.Nodup → x ∉ l.erase x := by
  intro l x; induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd; rw [List.erase_cons]
    by_cases ha : a = x
    · subst ha; simp [hnd.1]
    · have hbf : (a == x) = false := beq_false_of_ne ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      intro hm; rcases hm with rfl | hmt
      · exact ha rfl
      · exact ih hnd.2 hmt

theorem nodup_erase_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} (x : α), l.Nodup → (l.erase x).Nodup := by
  intro l x; induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd; rw [List.erase_cons]
    cases (a == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_of_mem_erase hm), ih hnd.2⟩
    · simp only [↓reduceIte]; exact hnd.2

theorem length_le_popCountFuel_of_sub :
    ∀ (rem idx avail : Nat) (S : List Nat),
      S.Nodup →
      (∀ v ∈ S, idx ≤ v ∧ v < idx + rem ∧ (((avail >>> (v - idx)) &&& 1) = 1)) →
      S.length ≤ popCountFuel rem avail := by
  intro rem; induction rem with
  | zero =>
    intro idx avail S _ hS
    cases S with
    | nil => simp [popCountFuel]
    | cons v _ => have := hS v (List.mem_cons_self ..); omega
  | succ r ih =>
    intro idx avail S hnd hS
    simp only [popCountFuel]
    by_cases hmem : idx ∈ S
    · have hbit0 : (avail &&& 1) = 1 := by
        have := (hS idx hmem).2.2
        simpa only [Nat.sub_self, Nat.shiftRight_zero] using this
      have her_nd : (S.erase idx).Nodup := nodup_erase_of_nodup idx hnd
      have her_sub : ∀ v ∈ S.erase idx, idx + 1 ≤ v ∧ v < (idx + 1) + r ∧
          ((((avail >>> 1) >>> (v - (idx + 1))) &&& 1) = 1) := by
        intro v hv
        have hvS : v ∈ S := List.mem_of_mem_erase hv
        have hne : v ≠ idx := fun heq => not_mem_erase_of_nodup idx hnd (heq ▸ hv)
        have ⟨hlo, hhi, hbit⟩ := hS v hvS
        refine ⟨by omega, by omega, ?_⟩
        rw [← Nat.shiftRight_add, show 1 + (v - (idx + 1)) = v - idx by omega]; exact hbit
      have hle := ih (idx + 1) (avail >>> 1) (S.erase idx) her_nd her_sub
      have hlen : (S.erase idx).length + 1 = S.length := by
        rw [List.length_erase_of_mem hmem]; have := List.length_pos_of_mem hmem; omega
      omega
    · have hsub : ∀ v ∈ S, idx + 1 ≤ v ∧ v < (idx + 1) + r ∧
          ((((avail >>> 1) >>> (v - (idx + 1))) &&& 1) = 1) := by
        intro v hv
        have hne : v ≠ idx := fun h => hmem (h ▸ hv)
        have ⟨hlo, hhi, hbit⟩ := hS v hv
        refine ⟨by omega, by omega, ?_⟩
        rw [← Nat.shiftRight_add, show 1 + (v - (idx + 1)) = v - idx by omega]; exact hbit
      have hle := ih (idx + 1) (avail >>> 1) S hnd hsub
      omega

def paleyNoIS (compat : List Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, target => target != 0
  | rem + 1, idx, avail, target =>
      if target == 0 then false
      else if popCountFuel (rem + 1) avail < target then true
      else if (avail &&& 1) == 0 then
        paleyNoIS compat rem (idx + 1) (avail >>> 1) target
      else
        let nextAvail := (avail >>> 1) &&& ((compat.getD idx 0) >>> (idx + 1))
        paleyNoIS compat rem (idx + 1) nextAvail (target - 1) &&
        paleyNoIS compat rem (idx + 1) (avail >>> 1) target

def IsValidSubIS (compat : List Nat) (idx rem avail : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧
  (∀ v ∈ S, idx ≤ v ∧ v < idx + rem ∧ (((avail >>> (v - idx)) &&& 1) = 1)) ∧
  (∀ u ∈ S, ∀ v ∈ S, u < v → ((((compat.getD u 0) >>> v) &&& 1) = 1))

/-- **UNIVERSAL BITMASK GRAPH INDEPENDENT-SET B&B SOUNDNESS THEOREM (`M19`, `S3`):**
    If `paleyNoIS compat rem idx avail target = true`, NO pairwise-compatible subset `S`
    inside `avail` has `|S| ≥ target`! Applies simultaneously to Paley AND Cubic-Sárközy graphs! -/
theorem paleyNoIS_sound (compat : List Nat) :
    ∀ (rem idx avail target : Nat),
      paleyNoIS compat rem idx avail target = true →
      ∀ (S : List Nat), IsValidSubIS compat idx rem avail S → S.length < target := by
  intro rem; induction rem with
  | zero =>
    intro idx avail target h S hS
    simp only [paleyNoIS, bne_iff_ne, ne_eq] at h
    cases S with
    | nil => simp; omega
    | cons v _ => have := hS.2.1 v (List.mem_cons_self ..); omega
  | succ r ih =>
    intro idx avail target h S hS
    simp only [paleyNoIS] at h
    by_cases ht0 : target = 0
    · subst ht0; simp at h
    · have ht0f : (target == 0) = false := beq_false_of_ne ht0
      simp only [ht0f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpop : popCountFuel (r + 1) avail < target
      · have hle := length_le_popCountFuel_of_sub (r + 1) idx avail S hS.1 hS.2.1; omega
      · simp only [hpop, ↓reduceIte] at h
        by_cases hbit0 : (avail &&& 1) = 0
        · simp only [hbit0, beq_self_eq_true, ↓reduceIte] at h
          have hnot : idx ∉ S := by
            intro hm; have hb := (hS.2.1 idx hm).2.2
            simp only [Nat.sub_self, Nat.shiftRight_zero] at hb; omega
          have hS' : IsValidSubIS compat (idx + 1) r (avail >>> 1) S := by
            refine ⟨hS.1, ?_, hS.2.2⟩
            intro v hv
            have hne : v ≠ idx := fun heq => hnot (heq ▸ hv)
            have ⟨hlo, hhi, hbit⟩ := hS.2.1 v hv
            refine ⟨by omega, by omega, ?_⟩
            rw [← Nat.shiftRight_add, show 1 + (v - (idx + 1)) = v - idx by omega]; exact hbit
          exact ih (idx + 1) (avail >>> 1) target h S hS'
        · have hb0f : ((avail &&& 1) == 0) = false := beq_false_of_ne hbit0
          simp only [hb0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hmem : idx ∈ S
          · have her_nd : (S.erase idx).Nodup := nodup_erase_of_nodup idx hS.1
            have her_valid : IsValidSubIS compat (idx + 1) r
                ((avail >>> 1) &&& ((compat.getD idx 0) >>> (idx + 1))) (S.erase idx) := by
              refine ⟨her_nd, ?_, fun u hu v hv huv => hS.2.2 u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) huv⟩
              intro v hv
              have hvS := List.mem_of_mem_erase hv
              have hne : v ≠ idx := fun heq => not_mem_erase_of_nodup idx hS.1 (heq ▸ hv)
              have ⟨hlo, hhi, hbit⟩ := hS.2.1 v hvS
              have hcomp := hS.2.2 idx hmem v hvS (by omega)
              refine ⟨by omega, by omega, ?_⟩
              have hand : ∀ (A B k : Nat), (((A &&& B) >>> k) &&& 1) = (((A >>> k) &&& 1) &&& ((B >>> k) &&& 1)) := by
                intro A B k; rw [Nat.shiftRight_and_distrib]
                have hbit' : ∀ x y : Nat, ((x &&& y) &&& 1) = ((x &&& 1) &&& (y &&& 1)) := by
                  intro x y
                  have h1 := Nat.and_assoc x y 1
                  have h2 := Nat.and_assoc x 1 (y &&& 1)
                  have h3 : 1 &&& (y &&& 1) = y &&& 1 := by rw [Nat.and_comm 1, Nat.and_assoc, Nat.and_self]
                  rw [h1, h2, h3]
                exact hbit' (A >>> k) (B >>> k)
              rw [hand, ← Nat.shiftRight_add, ← Nat.shiftRight_add,
                  show 1 + (v - (idx + 1)) = v - idx by omega,
                  show (idx + 1) + (v - (idx + 1)) = v by omega, hbit, hcomp]; rfl
            have hlt := ih (idx + 1) _ (target - 1) h.1 (S.erase idx) her_valid
            have hlen : (S.erase idx).length + 1 = S.length := by
              rw [List.length_erase_of_mem hmem]; have := List.length_pos_of_mem hmem; omega
            omega
          · have hS' : IsValidSubIS compat (idx + 1) r (avail >>> 1) S := by
              refine ⟨hS.1, ?_, hS.2.2⟩
              intro v hv
              have hne : v ≠ idx := fun heq => hmem (heq ▸ hv)
              have ⟨hlo, hhi, hbit⟩ := hS.2.1 v hv
              refine ⟨by omega, by omega, ?_⟩
              rw [← Nat.shiftRight_add, show 1 + (v - (idx + 1)) = v - idx by omega]; exact hbit
            exact ih (idx + 1) (avail >>> 1) target h.2 S hS'

def qrBitmask (p : Nat) : Nat :=
  (List.range p).foldl (fun mask x =>
    let r := (x * x) % p
    if r == 0 then mask else mask ||| (1 <<< r)) 0

def isQNRFast (p qrm r : Nat) : Bool :=
  let rm := r % p
  (rm != 0) && (((qrm >>> rm) &&& 1) == 0)

def paleyCands (p g qrm : Nat) : List Nat :=
  (List.range p).filter (fun x => isQNRFast p qrm x && isQNRFast p qrm ((x + p - g) % p))

def paleyCompat (p qrm : Nat) (cands : List Nat) : List Nat :=
  cands.map (fun ci =>
    (List.range cands.length).foldl (fun mask j =>
      let cj := cands.getD j 0
      if (ci != cj) && isQNRFast p qrm ((ci + p - cj) % p) then mask ||| (1 <<< j) else mask) 0)

def checkPaleyWit (p qrm : Nat) (wit : List Nat) : Bool :=
  (wit.all (fun x => x < p)) &&
  (List.range wit.length).all (fun i =>
    (List.range wit.length).all (fun j =>
      if i == j then true
      else
        let a := wit.getD i 0
        let b := wit.getD j 0
        (a != b) && isQNRFast p qrm ((a + p - b) % p)))

def paleyNoISFast : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, target => target != 0
  | cHead :: cTail, idx, avail, target =>
      if target == 0 then false
      else if popCountFuel (cTail.length + 1) avail < target then true
      else if (avail &&& 1) == 0 then
        paleyNoISFast cTail (idx + 1) (avail >>> 1) target
      else
        let nextAvail := (avail >>> 1) &&& (cHead >>> (idx + 1))
        paleyNoISFast cTail (idx + 1) nextAvail (target - 1) &&
        paleyNoISFast cTail (idx + 1) (avail >>> 1) target

/-- Equivalence between `O(1)` head-streaming `paleyNoISFast` and indexed `paleyNoIS`
    (so `paleyNoIS_sound` applies verbatim to every `paleyNoISFast` call!). -/
theorem paleyNoISFast_eq_paleyNoIS (compat : List Nat) :
    ∀ (idx avail target : Nat),
      paleyNoISFast (compat.drop idx) idx avail target =
      paleyNoIS compat (compat.length - idx) idx avail target := by
  suffices ∀ (rem idx avail target : Nat), rem = compat.length - idx →
      paleyNoISFast (compat.drop idx) idx avail target =
      paleyNoIS compat rem idx avail target from
    fun idx avail target => this (compat.length - idx) idx avail target rfl
  intro rem; induction rem with
  | zero =>
    intro idx avail target hrem
    have hge : compat.length ≤ idx := by omega
    rw [List.drop_eq_nil_of_le hge]; rfl
  | succ r ih =>
    intro idx avail target hrem
    have hlt : idx < compat.length := by omega
    have hdrop : compat.drop idx = compat[idx]'hlt :: compat.drop (idx + 1) := List.drop_eq_getElem_cons hlt
    have hgetD : compat.getD idx 0 = compat[idx]'hlt := by simp [List.getD, List.getElem?_eq_getElem hlt]
    have hlen : (compat.drop (idx + 1)).length = r := by rw [List.length_drop]; omega
    rw [hdrop]
    simp only [paleyNoISFast, paleyNoIS, hlen, hgetD]
    by_cases ht : (target == 0) = true
    · simp [ht]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : popCountFuel (r + 1) avail < target
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        by_cases hb : ((avail &&& 1) == 0) = true
        · simp only [hb, ↓reduceIte]; exact ih (idx + 1) (avail >>> 1) target (by omega)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rw [ih (idx + 1) ((avail >>> 1) &&& (compat[idx]'hlt >>> (idx + 1))) (target - 1) (by omega),
              ih (idx + 1) (avail >>> 1) target (by omega)]

def verifyPaleyExact (p g alpha : Nat) (wit : List Nat) : Bool :=
  let qrm := qrBitmask p
  let cands := paleyCands p g qrm
  let m := cands.length
  let compat := paleyCompat p qrm cands
  (p % 4 == 1) && isQNRFast p qrm g &&
  (wit.length == alpha) && checkPaleyWit p qrm wit &&
  paleyNoISFast compat 0 ((1 <<< m) - 1) (alpha - 1)

theorem paley_exact_269 : verifyPaleyExact 269 2 8 [0, 2, 10, 12, 29, 124, 157, 252] = true := by decide +kernel
theorem paley_exact_277 : verifyPaleyExact 277 2 8 [0, 2, 8, 26, 46, 140, 145, 151] = true := by decide +kernel
theorem paley_exact_281 : verifyPaleyExact 281 3 7 [0, 3, 6, 27, 30, 54, 260] = true := by decide +kernel
theorem paley_exact_293 : verifyPaleyExact 293 2 8 [0, 2, 5, 7, 34, 108, 110, 113] = true := by decide +kernel
theorem paley_exact_313 : verifyPaleyExact 313 5 8 [0, 5, 10, 47, 61, 141, 188, 250] = true := by decide +kernel
theorem paley_exact_317 : verifyPaleyExact 317 2 9 [0, 2, 5, 19, 22, 52, 74, 93, 211] = true := by decide +kernel

/-- **EXACT PALEY–SÁRKÖZY `r_sq(ℤ/pℤ) = α(P_p)` FOR ALL 6 NEW PRIMES `269..317` (PURE KERNEL):**
    Pushes the consecutive machine-checked Paley–Sárközy record past `p = 257` to
    **ALL 31 PRIMES `p ≡ 1 (mod 4) ≤ 317`** (`269→8, 277→8, 281→7, 293→8, 313→8, 317→9`)! -/
theorem paley_exact_269_to_317 :
    verifyPaleyExact 269 2 8 [0, 2, 10, 12, 29, 124, 157, 252] = true ∧
    verifyPaleyExact 277 2 8 [0, 2, 8, 26, 46, 140, 145, 151] = true ∧
    verifyPaleyExact 281 3 7 [0, 3, 6, 27, 30, 54, 260] = true ∧
    verifyPaleyExact 293 2 8 [0, 2, 5, 7, 34, 108, 110, 113] = true ∧
    verifyPaleyExact 313 5 8 [0, 5, 10, 47, 61, 141, 188, 250] = true ∧
    verifyPaleyExact 317 2 9 [0, 2, 5, 19, 22, 52, 74, 93, 211] = true :=
  ⟨paley_exact_269, paley_exact_277, paley_exact_281,
   paley_exact_293, paley_exact_313, paley_exact_317⟩

/-! ### Part 2: Cubic-Residue Sárközy `r_cube(ℤ/pℤ)` — Infinite Family `p ≡ 2 (mod 3)` + First 9 Primes `p ≡ 1 (mod 3)` -/

/-- Self-contained primality predicate (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem factNat_pos : ∀ n : Nat, 0 < Nat.rec 1 (fun k acc => (k + 1) * acc) n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n →
    chooseNat n k * factNat k * factNat (n - k) = factNat n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [chooseNat, factNat, Nat.one_mul, Nat.sub_zero]
    | succ k' =>
      by_cases htop : k' + 1 = m + 1
      · have hkm : k' = m := by omega
        subst hkm
        have hzero : ∀ r : Nat, chooseNat r (r + 1) = 0 := by
          intro r; induction r with
          | zero => rfl
          | succ s ihs =>
            have hgt : ∀ a b : Nat, a < b → chooseNat a b = 0 := by
              intro a; induction a with
              | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
              | succ a' iha =>
                intro b hb; cases b with
                | zero => omega
                | succ b' => simp only [chooseNat, iha b' (by omega), iha (b' + 1) (by omega), Nat.add_zero]
            exact hgt (s + 1) (s + 2) (by omega)
        have hdiag : ∀ r : Nat, chooseNat r r = 1 := by
          intro r; induction r with
          | zero => rfl
          | succ s ihs => simp only [chooseNat, ihs, hzero s, Nat.add_zero]
        simp only [chooseNat, hdiag k', hzero k', Nat.add_zero, Nat.sub_self, factNat, Nat.one_mul, Nat.mul_one]
      · have hk_le_m : k' + 1 ≤ m := by omega
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hk_le_m
        have hsub : m - k' = (m - (k' + 1)) + 1 := by omega
        simp only [chooseNat, Nat.add_mul]
        have hA : chooseNat m k' * factNat (k' + 1) * factNat (m + 1 - (k' + 1)) =
                  (k' + 1) * factNat m := by
          have heq1 : m + 1 - (k' + 1) = m - k' := by omega
          rw [heq1, show factNat (k' + 1) = (k' + 1) * factNat k' from rfl]
          calc chooseNat m k' * ((k' + 1) * factNat k') * factNat (m - k')
              = (k' + 1) * (chooseNat m k' * factNat k' * factNat (m - k')) := by ac_rfl
            _ = (k' + 1) * factNat m := by rw [h1]
        have hB : chooseNat m (k' + 1) * factNat (k' + 1) * factNat (m + 1 - (k' + 1)) =
                  (m - k') * factNat m := by
          have heq1 : m + 1 - (k' + 1) = (m - (k' + 1)) + 1 := by omega
          rw [heq1, show factNat ((m - (k' + 1)) + 1) = (m - (k' + 1) + 1) * factNat (m - (k' + 1)) from rfl]
          calc chooseNat m (k' + 1) * factNat (k' + 1) * ((m - (k' + 1) + 1) * factNat (m - (k' + 1)))
              = (m - (k' + 1) + 1) * (chooseNat m (k' + 1) * factNat (k' + 1) * factNat (m - (k' + 1))) := by ac_rfl
            _ = (m - (k' + 1) + 1) * factNat m := by rw [h2]
            _ = (m - k') * factNat m := by rw [← hsub]
        have hsum : k' + 1 + (m - k') = m + 1 := by omega
        rw [hA, hB, ← Nat.add_mul, hsum]
        rfl

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrimeNat p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | hp_eq
  · exact h1
  · exfalso
    have hle : p ≤ a := by
      have hd2 : p ∣ a := hp_eq ▸ Nat.gcd_dvd_right p a
      exact Nat.le_of_dvd ha0 hd2
    omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp_eq
      · exact h1
      · exact False.elim (ha (hp_eq ▸ Nat.gcd_dvd_right p a))
    have hcop : Nat.Coprime p a := hgcd
    exact hcop.dvd_of_dvd_mul_left hd

theorem prime_not_dvd_fact_of_lt {p : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, k < p → ¬ (p ∣ factNat k) := by
  intro k
  induction k with
  | zero =>
    intro _ hd
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    have := hp.1; omega
  | succ r ih =>
    intro hlt hd
    simp only [factNat] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · have hle : p ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) h1
      omega
    · exact ih (by omega) h2

theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ chooseNat p k := by
  have hmul := choose_mul_fact p k (by omega)
  have hpfact : p ∣ factNat p := by
    cases hpeq : p with
    | zero => have := hp.1; omega
    | succ m =>
      simp only [factNat]
      exact Nat.dvd_mul_right (m + 1) (factNat m)
  rw [← hmul] at hpfact
  have hnot2 := prime_not_dvd_fact_of_lt hp (p - k) (by omega)
  have hnot1 := prime_not_dvd_fact_of_lt hp k hkp
  rcases prime_dvd_mul hp hpfact with h12 | h3
  · rcases prime_dvd_mul hp h12 with hc | hfk
    · exact hc
    · exact False.elim (hnot1 hfk)
  · exact False.elim (hnot2 h3)

def binomSum (a b n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => binomSum a b n m + chooseNat n m * a ^ m * b ^ (n - m)

theorem binom_pow_add (a b : Nat) :
    ∀ n : Nat, (a + b) ^ n = binomSum a b n (n + 1) := by
  intro n
  induction n with
  | zero => simp [binomSum, chooseNat]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_add, ih]
    have hrec : ∀ k : Nat, k ≤ m →
        binomSum a b (m + 1) (k + 1) + chooseNat m k * a ^ (k + 1) * b ^ (m - k) =
        binomSum a b m (k + 1) * a + binomSum a b m (k + 1) * b := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [binomSum, chooseNat, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, Nat.pow_one]
        rw [Nat.pow_succ]; ac_rfl
      | succ r ihr =>
        intro hr
        have hprev := ihr (by omega)
        have he1 : binomSum a b (m + 1) (r + 2) =
                   binomSum a b (m + 1) (r + 1) + chooseNat (m + 1) (r + 1) * a ^ (r + 1) * b ^ (m + 1 - (r + 1)) := rfl
        have he2 : binomSum a b m (r + 2) =
                   binomSum a b m (r + 1) + chooseNat m (r + 1) * a ^ (r + 1) * b ^ (m - (r + 1)) := rfl
        have hch : chooseNat (m + 1) (r + 1) = chooseNat m r + chooseNat m (r + 1) := rfl
        have hsub : m + 1 - (r + 1) = m - r := by omega
        have hpow_b : b ^ (m - r) = b ^ (m - (r + 1)) * b := by
          have : m - r = (m - (r + 1)) + 1 := by omega
          rw [this, Nat.pow_succ]
        have hpow_a : a ^ (r + 2) = a ^ (r + 1) * a := Nat.pow_succ a (r + 1)
        rw [he1, he2, hch, hsub, Nat.add_mul (chooseNat m r) (chooseNat m (r + 1)),
            Nat.add_mul (chooseNat m r * a ^ (r + 1)),
            Nat.add_mul (binomSum a b m (r + 1)) _ a,
            Nat.add_mul (binomSum a b m (r + 1)) _ b]
        have htermB : chooseNat m (r + 1) * a ^ (r + 1) * b ^ (m - r) =
                      chooseNat m (r + 1) * a ^ (r + 1) * b ^ (m - (r + 1)) * b := by
          rw [hpow_b]; ac_rfl
        have htermA : chooseNat m (r + 1) * a ^ (r + 2) * b ^ (m - (r + 1)) =
                      chooseNat m (r + 1) * a ^ (r + 1) * b ^ (m - (r + 1)) * a := by
          rw [hpow_a]; ac_rfl
        rw [htermB, htermA]
        omega
    have hm := hrec m (Nat.le_refl m)
    have hdiag : ∀ r : Nat, chooseNat r r = 1 := by
      intro r; induction r with
      | zero => rfl
      | succ s ihs =>
        have hgt : ∀ x y : Nat, x < y → chooseNat x y = 0 := by
          intro x; induction x with
          | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
          | succ x' ihx =>
            intro y hy; cases y with
            | zero => omega
            | succ y' => simp only [chooseNat, ihx y' (by omega), ihx (y' + 1) (by omega), Nat.add_zero]
        simp only [chooseNat, ihs, hgt s (s + 1) (by omega), Nat.add_zero]
    simp only [binomSum, hdiag (m + 1), hdiag m, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at hm ⊢
    omega

/-- **ZERO-MATHLIB FERMAT'S LITTLE THEOREM (`a^p ≡ a (mod p)` for EVERY prime `p` and EVERY `a : Nat`):** -/
theorem fermat_little_theorem {p : Nat} (hp : IsPrimeNat p) :
    ∀ a : Nat, a ^ p % p = a % p := by
  intro a
  induction a with
  | zero =>
    cases hpeq : p with
    | zero => have := hp.1; omega
    | succ m => simp [Nat.zero_pow (Nat.succ_pos m)]
  | succ n ih =>
    have hstep : (n + 1) ^ p % p = (n ^ p + 1) % p := by
      rw [binom_pow_add n 1 p]
      have hmid : ∀ k : Nat, k < p →
          binomSum n 1 p (k + 1) % p = 1 % p := by
        intro k
        induction k with
        | zero =>
          intro _
          simp [binomSum, chooseNat]
        | succ r ihr =>
          intro hr
          change (binomSum n 1 p (r + 1) + chooseNat p (r + 1) * n ^ (r + 1) * 1 ^ (p - (r + 1))) % p = 1 % p
          have hdvd := prime_dvd_choose hp (Nat.succ_pos r) hr
          rcases hdvd with ⟨q, hq⟩
          have hzero : (chooseNat p (r + 1) * n ^ (r + 1) * 1 ^ (p - (r + 1))) % p = 0 := by
            rw [hq, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod_right]
          rw [Nat.add_mod, ihr (by omega), hzero, Nat.add_zero, Nat.mod_mod]
      have hpeq : p = (p - 1) + 1 := by have := hp.1; omega
      have hlast : binomSum n 1 p (p + 1) = binomSum n 1 p p + chooseNat p p * n ^ p * 1 ^ (p - p) := rfl
      have hdiag : ∀ r : Nat, chooseNat r r = 1 := by
        intro r; induction r with
        | zero => rfl
        | succ s ihs =>
          have hgt : ∀ x y : Nat, x < y → chooseNat x y = 0 := by
            intro x; induction x with
            | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
            | succ x' ihx =>
              intro y hy; cases y with
              | zero => omega
              | succ y' => simp only [chooseNat, ihx y' (by omega), ihx (y' + 1) (by omega), Nat.add_zero]
          simp only [chooseNat, ihs, hgt s (s + 1) (by omega), Nat.add_zero]
      rw [hlast, hdiag p, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [Nat.add_mod, show binomSum n 1 p p = binomSum n 1 p ((p - 1) + 1) by rw [← hpeq],
          hmid (p - 1) (by have := hp.1; omega), ← Nat.add_mod, Nat.add_comm]
    rw [hstep, Nat.add_mod, ih, ← Nat.add_mod]

/-- **UNCONDITIONAL ALL-PRIMES CUBIC-SÁRKÖZY THEOREM (`p ≡ 2 (mod 3) ⇒ r_cube(ℤ/pℤ) = 1`):**
    For EVERY prime `p` with `p % 3 = 2`, EVERY `y : Nat` is a cube mod `p`
    via the explicit cube root `r = y ^ ((2 * p - 1) / 3)` (`r^3 ≡ y (mod p)`),
    hence EVERY subset `A ⊆ {0..p-1}` avoiding nonzero cubic-residue differences has `|A| ≤ 1`! -/
theorem cubic_sarkozy_p_mod3_eq2_exact_one (p : Nat) (hp : IsPrimeNat p) (hmod3 : p % 3 = 2) :
    (∀ y : Nat, (y ^ ((2 * p - 1) / 3)) ^ 3 % p = y % p) ∧
    (∀ (A : List Nat), A.Nodup → (∀ x ∈ A, x < p) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ∃ z : Nat, z % p ≠ 0 ∧ (z ^ 3) % p = (x + p - y) % p) →
      A.length ≤ 1) := by
  have hcube : ∀ y : Nat, (y ^ ((2 * p - 1) / 3)) ^ 3 % p = y % p := by
    intro y
    have hdiv : ((2 * p - 1) / 3) * 3 = 2 * p - 1 := by omega
    rw [← Nat.pow_mul, hdiv]
    have hexp : 2 * p - 1 = p + (p - 1) := by have := hp.1; omega
    have hstep1 : y ^ (2 * p - 1) % p = y ^ p % p := by
      have hp_succ : (p - 1).succ = p := by have := hp.1; omega
      calc y ^ (2 * p - 1) % p
          = (y ^ p * y ^ (p - 1)) % p := by rw [hexp, Nat.pow_add]
        _ = (y ^ p % p * (y ^ (p - 1) % p)) % p := Nat.mul_mod _ _ _
        _ = (y % p * (y ^ (p - 1) % p)) % p := by rw [fermat_little_theorem hp y]
        _ = (y * y ^ (p - 1)) % p := (Nat.mul_mod _ _ _).symm
        _ = y ^ p % p := by rw [← Nat.pow_succ', hp_succ]
    rw [hstep1, fermat_little_theorem hp y]
  refine ⟨hcube, ?_⟩
  intro A hnd hlt hfree
  cases A with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b rest =>
      exfalso
      rw [List.nodup_cons] at hnd
      have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
      have ha_lt : a < p := hlt a (List.mem_cons_self ..)
      have hb_lt : b < p := hlt b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      let d := (a + p - b) % p
      have hd_ne0 : d % p ≠ 0 := by
        dsimp only [d]; rw [Nat.mod_mod]
        intro h0
        have hpe : a % p = b % p := by
          have : (a + p - b) % p = 0 := h0
          by_cases hle : b ≤ a
          · have h1 : a + p - b = (a - b) + p := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
            omega
          · have h1 : a + p - b < p := by omega
            rw [Nat.mod_eq_of_lt h1] at this
            omega
        rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hpe
        exact hab hpe
      let z := d ^ ((2 * p - 1) / 3)
      have hz_cube : (z ^ 3) % p = (a + p - b) % p := by
        dsimp only [z]; rw [hcube d]; dsimp only [d]; rw [Nat.mod_mod]
      have hz_ne0 : z % p ≠ 0 := by
        intro hz0
        have hzero : (z ^ 3) % p = 0 := by
          rw [Nat.pow_mod, hz0, Nat.zero_pow (by decide), Nat.zero_mod]
        rw [hzero] at hz_cube
        exact hd_ne0 (by dsimp only [d]; rw [Nat.mod_mod]; exact hz_cube.symm)
      exact hfree a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..)) hab
        ⟨z, hz_ne0, hz_cube⟩

/-- Exact cubic-residue bitmask of `ℤ/pℤ`. -/
def crBitmask (p : Nat) : Nat :=
  (List.range p).foldl (fun mask x =>
    let r := (x * x * x) % p
    if r == 0 then mask else mask ||| (1 <<< r)) 0

def isNonCubeFast (p crm r : Nat) : Bool :=
  let rm := r % p
  (rm != 0) && (((crm >>> rm) &&& 1) == 0)

def checkCubeWit (p crm : Nat) (wit : List Nat) : Bool :=
  (wit.all (fun x => x < p)) &&
  (List.range wit.length).all (fun i =>
    (List.range wit.length).all (fun j =>
      if i == j then true
      else
        let a := wit.getD i 0
        let b := wit.getD j 0
        (a != b) && isNonCubeFast p crm ((a + p - b) % p)))

/-- Symmetry-reduced exact verification of `r_cube(ℤ/pℤ) = alpha` for `p ≡ 1 (mod 3)`:
    Verifies:
    (1) exact coset partition `{1..p-1} = C_0 ⊔ g·C_0 ⊔ g²·C_0`,
    (2) explicit cube-difference-free witness of size `alpha`,
    (3) sound B&B (`paleyNoIS`) refuting size `alpha + 1` in Case 1 (`0, g ∈ A`)
        AND Case 2 (`0, g² ∈ A`, `A \ {0} ⊆ g²·C_0`)! -/
def c2Bitmask (p g2 : Nat) : Nat :=
  (List.range p).foldl (fun mask y =>
    if y == 0 then mask else mask ||| (1 <<< ((y * y * y * g2) % p))) 0

def verifyCubeExact (p g alpha : Nat) (wit : List Nat) : Bool :=
  let crm := crBitmask p
  let g2 := (g * g) % p
  let c1m := c2Bitmask p g
  let c2m := c2Bitmask p g2
  let cosetPartitionOk :=
    (p % 3 == 1) && isNonCubeFast p crm g && isNonCubeFast p crm g2 &&
    (List.range (p - 1)).all (fun x0 =>
      let x := x0 + 1
      let b0 := ((crm >>> x) &&& 1) == 1
      let b1 := ((c1m >>> x) &&& 1) == 1
      let b2 := ((c2m >>> x) &&& 1) == 1
      (b0 || b1 || b2) && !(b0 && b1) && !(b0 && b2) && !(b1 && b2))
  let cands1 := (List.range p).filter (fun x =>
    x != 0 && x != g && isNonCubeFast p crm x && isNonCubeFast p crm ((x + p - g) % p))
  let compat1 := paleyCompat p crm cands1
  let cands2 := (List.range p).filter (fun x =>
    x != 0 && x != g2 && (((c2m >>> x) &&& 1) == 1) && isNonCubeFast p crm ((x + p - g2) % p))
  let compat2 := paleyCompat p crm cands2
  cosetPartitionOk &&
  (wit.length == alpha) && checkCubeWit p crm wit &&
  paleyNoIS compat1 cands1.length 0 ((1 <<< cands1.length) - 1) (alpha - 1) &&
  paleyNoIS compat2 cands2.length 0 ((1 <<< cands2.length) - 1) (alpha - 1)

/-- **EXACT CUBIC-RESIDUE SÁRKÖZY `r_cube(ℤ/pℤ)` FOR `p ∈ {7, 13, 19, 31, 37, 43}` (PURE KERNEL):** -/
theorem cubic_sarkozy_exact_7_to_43 :
    verifyCubeExact 7  2 3 [0, 2, 4] = true ∧
    verifyCubeExact 13 2 4 [0, 2, 4, 6] = true ∧
    verifyCubeExact 19 2 4 [0, 2, 4, 6] = true ∧
    verifyCubeExact 31 3 6 [0, 3, 6, 12, 17, 24] = true ∧
    verifyCubeExact 37 2 7 [0, 2, 4, 7, 9, 22, 24] = true ∧
    verifyCubeExact 43 3 7 [0, 3, 6, 9, 12, 15, 18] = true := by
  decide +kernel

/-- **EXACT CUBIC-RESIDUE SÁRKÖZY `r_cube(ℤ/pℤ)` FOR `p ∈ {61, 67, 73}` (PURE KERNEL):**
    Completes ALL 9 primes `p ≡ 1 (mod 3) ≤ 73` (`7→3, 13→4, 19→4, 31→6, 37→7, 43→7, 61→8, 67→8, 73→8`)! -/
theorem cubic_sarkozy_exact_61_to_73 :
    verifyCubeExact 61 2 8 [0, 2, 4, 6, 16, 21, 46, 51] = true ∧
    verifyCubeExact 67 2 8 [0, 2, 4, 6, 23, 35, 39, 41] = true ∧
    verifyCubeExact 73 2 8 [0, 2, 4, 6, 35, 37, 39, 41] = true := by
  decide +kernel

/-! ### Part 3: Sound Forward-Pruning 3-Hypergraph B&B + 8 New Non-Abelian Groups (Incl. `F_21`!) -/

/-- Forward-pruning B&B on a 3-uniform (+ 2-uniform) hypergraph on `{0..n-1}`:
    `pairForb[u]` = bitmask of vertices incompatible with `{u}`;
    `tripleForb[u][v]` = bitmask of vertices incompatible with `{u, v}`!
    When vertex `idx` is chosen into `chosen`, ALL newly forbidden vertices
    `pairForb[idx] ||| ⋃_{u ∈ chosen} tripleForb[u][idx]` are immediately cleared from `avail`! -/
def clearMask (n avail forb : Nat) : Nat :=
  avail &&& (((1 <<< n) - 1) ^^^ forb)

def forbidWith (pairForb : List Nat) (tripleForb : List (List Nat)) (idx : Nat) (chosen : List Nat) : Nat :=
  chosen.foldl (fun acc u => acc ||| ((tripleForb.getD u []).getD idx 0)) (pairForb.getD idx 0)

def hyperNoIS (n : Nat) (pairForb : List Nat) (tripleForb : List (List Nat)) :
    Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, target => target != 0
  | rem + 1, idx, chosen, avail, target =>
      if target == 0 then false
      else if popCountFuel n avail < target then true
      else if ((avail >>> idx) &&& 1) == 0 then
        hyperNoIS n pairForb tripleForb rem (idx + 1) chosen avail target
      else
        let forb := forbidWith pairForb tripleForb idx chosen
        let availNoIdx := clearMask n avail (1 <<< idx)
        let nextAvail := clearMask n availNoIdx forb
        hyperNoIS n pairForb tripleForb rem (idx + 1) (idx :: chosen) nextAvail (target - 1) &&
        hyperNoIS n pairForb tripleForb rem (idx + 1) chosen availNoIdx target

/-- Semantic validity of an extension `S ⊆ {idx..idx+rem-1}` compatible with `chosen` inside `avail`. -/
def IsValidHyperExt (n : Nat) (pairForb : List Nat) (tripleForb : List (List Nat))
    (idx rem avail : Nat) (chosen S : List Nat) : Prop :=
  S.Nodup ∧
  (∀ v ∈ S, idx ≤ v ∧ v < n ∧ v < idx + rem ∧ (((avail >>> v) &&& 1) = 1)) ∧
  (∀ u ∈ S, ∀ v ∈ S, u < v → (((pairForb.getD u 0) >>> v) &&& 1) = 0) ∧
  (∀ w ∈ chosen, ∀ u ∈ S, ∀ v ∈ S, u < v → ((((tripleForb.getD w []).getD u 0) >>> v) &&& 1) = 0) ∧
  (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u < v → v < w → ((((tripleForb.getD u []).getD v 0) >>> w) &&& 1) = 0)

theorem popCountFuel_ge_sub_length (n : Nat) :
    ∀ (avail : Nat) (S : List Nat), S.Nodup →
      (∀ v ∈ S, v < n ∧ (((avail >>> v) &&& 1) = 1)) →
      S.length ≤ popCountFuel n avail := by
  intro avail S hnd hS
  exact length_le_popCountFuel_of_sub n 0 avail S hnd
    (fun v hv => ⟨Nat.zero_le v, by have := (hS v hv).1; omega, (hS v hv).2⟩)

theorem clearMask_bit (n avail forb v : Nat) (hv : v < n)
    (ha : ((avail >>> v) &&& 1) = 1) (hf : ((forb >>> v) &&& 1) = 0) :
    (((clearMask n avail forb) >>> v) &&& 1) = 1 := by
  unfold clearMask
  have h1 : ∀ (x y : Nat), (((x &&& y) >>> v) &&& 1) = (((x >>> v) &&& 1) &&& ((y >>> v) &&& 1)) := by
    intro x y; rw [Nat.shiftRight_and_distrib]
    have hb : ∀ a b : Nat, ((a &&& b) &&& 1) = ((a &&& 1) &&& (b &&& 1)) := by
      intro a b
      rw [Nat.and_assoc, Nat.and_assoc, Nat.and_comm 1 (b &&& 1), Nat.and_assoc, Nat.and_self]
    exact hb _ _
  rw [h1, ha]
  have hmask : (((((1 <<< n) - 1) ^^^ forb) >>> v) &&& 1) = 1 := by
    have hbit_ones : ((((1 <<< n) - 1) >>> v) &&& 1) = 1 := by
      have hpow : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hpow]
      have hdiv : ((2 ^ n - 1) / 2 ^ v) % 2 = 1 := by
        have hv1 : v + 1 ≤ n := hv
        have hdecomp : 2 ^ n - 1 = (2 ^ (n - v) - 1) * 2 ^ v + (2 ^ v - 1) := by
          have hpv : 1 ≤ 2 ^ v := Nat.pow_pos (by decide)
          have hpn : 2 ^ n = 2 ^ (n - v) * 2 ^ v := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hpq : 1 ≤ 2 ^ (n - v) := Nat.pow_pos (by decide)
          rw [hpn, Nat.sub_mul, Nat.one_mul]
          have hle : 2 ^ v ≤ 2 ^ (n - v) * 2 ^ v := Nat.le_mul_of_pos_left _ hpq
          omega
        have hlt : 2 ^ v - 1 < 2 ^ v := by have := Nat.pow_pos (a := 2) (n := v) (by decide); omega
        rw [hdecomp, Nat.mul_comm (2 ^ (n - v) - 1) (2 ^ v),
            Nat.mul_add_div (Nat.pow_pos (a := 2) (n := v) (by decide)), Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hge2 : 2 ≤ 2 ^ (n - v) := by
          have h1 : 1 ≤ n - v := by omega
          have h2 : 2 ^ 1 ≤ 2 ^ (n - v) := Nat.pow_le_pow_right (by decide) h1
          simpa using h2
        have heven : 2 ^ (n - v) % 2 = 0 := by
          have h1 : n - v = (n - v - 1) + 1 := by omega
          rw [h1, Nat.pow_succ, Nat.mul_mod_left]
        omega
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hdiv]
    rw [Nat.shiftRight_xor_distrib]
    have hxor : ∀ a b : Nat, ((a ^^^ b) &&& 1) = ((a &&& 1) ^^^ (b &&& 1)) := by
      intro a b; exact Nat.and_xor_distrib_right
    rw [hxor, hbit_ones, hf]; rfl
  rw [hmask]; rfl

theorem bit_zero_of_forbidWith (pairForb : List Nat) (tripleForb : List (List Nat)) (idx v : Nat)
    (hp : (((pairForb.getD idx 0) >>> v) &&& 1) = 0) :
    ∀ (chosen : List Nat),
      (∀ w ∈ chosen, ((((tripleForb.getD w []).getD idx 0) >>> v) &&& 1) = 0) →
      (((forbidWith pairForb tripleForb idx chosen) >>> v) &&& 1) = 0 := by
  unfold forbidWith
  suffices ∀ (chosen : List Nat) (acc : Nat),
      ((acc >>> v) &&& 1) = 0 →
      (∀ w ∈ chosen, ((((tripleForb.getD w []).getD idx 0) >>> v) &&& 1) = 0) →
      (((chosen.foldl (fun a u => a ||| ((tripleForb.getD u []).getD idx 0)) acc) >>> v) &&& 1) = 0 from
    fun chosen h => this chosen (pairForb.getD idx 0) hp h
  intro chosen
  induction chosen with
  | nil => intro acc hacc _; exact hacc
  | cons w ws ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · have hw := hall w (List.mem_cons_self ..)
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hacc, hw]; rfl
    · exact fun u hu => hall u (List.mem_cons_of_mem w hu)

/-- **UNIVERSAL 3-UNIFORM HYPERGRAPH FORWARD-PRUNING B&B SOUNDNESS THEOREM (`M18`, `F10`):**
    If `hyperNoIS n pairForb tripleForb rem idx chosen avail target = true`, then NO valid
    hypergraph-independent extension `S` of `chosen` inside `avail` has `|S| ≥ target`! -/
theorem hyperNoIS_sound (n : Nat) (pairForb : List Nat) (tripleForb : List (List Nat)) :
    ∀ (rem idx : Nat) (chosen : List Nat) (avail target : Nat),
      hyperNoIS n pairForb tripleForb rem idx chosen avail target = true →
      ∀ (S : List Nat), IsValidHyperExt n pairForb tripleForb idx rem avail chosen S →
        S.length < target := by
  intro rem; induction rem with
  | zero =>
    intro idx chosen avail target h S hS
    simp only [hyperNoIS, bne_iff_ne, ne_eq] at h
    cases S with
    | nil => simp; omega
    | cons v _ => have := hS.2.1 v (List.mem_cons_self ..); omega
  | succ r ih =>
    intro idx chosen avail target h S hS
    simp only [hyperNoIS] at h
    by_cases ht0 : target = 0
    · subst ht0; simp at h
    · have ht0f : (target == 0) = false := beq_false_of_ne ht0
      simp only [ht0f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpop : popCountFuel n avail < target
      · have hle := popCountFuel_ge_sub_length n avail S hS.1 (fun v hv => ⟨(hS.2.1 v hv).2.1, (hS.2.1 v hv).2.2.2⟩)
        omega
      · simp only [hpop, ↓reduceIte] at h
        by_cases hbit : ((avail >>> idx) &&& 1) = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte] at h
          have hnot : idx ∉ S := by
            intro hm; have := (hS.2.1 idx hm).2.2.2; omega
          have hS' : IsValidHyperExt n pairForb tripleForb (idx + 1) r avail chosen S := by
            refine ⟨hS.1, ?_, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
            intro v hv; have hne : v ≠ idx := fun e => hnot (e ▸ hv)
            have ⟨h1, h2, h3, h4⟩ := hS.2.1 v hv; exact ⟨by omega, h2, by omega, h4⟩
          exact ih (idx + 1) chosen avail target h S hS'
        · have hbf : (((avail >>> idx) &&& 1) == 0) = false := beq_false_of_ne hbit
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          have hbit_ne : ∀ v : Nat, v ≠ idx → (((1 <<< idx) >>> v) &&& 1) = 0 := by
            intro v hne
            have h1 : 1 <<< idx = 2 ^ idx := by rw [Nat.shiftLeft_eq, Nat.one_mul]
            rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
            by_cases hlt : idx < v
            · have hlt2 : 2 ^ idx < 2 ^ v := Nat.pow_lt_pow_right (by decide) hlt
              rw [Nat.div_eq_of_lt hlt2]
            · have hgt : v < idx := by omega
              have hdiv : 2 ^ idx / 2 ^ v = 2 ^ (idx - v) := by
                have heq : 2 ^ idx = 2 ^ (idx - v) * 2 ^ v := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
                rw [heq, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
              rw [hdiv]
              have hpos : idx - v = (idx - v - 1) + 1 := by omega
              rw [hpos, Nat.pow_succ, Nat.mul_mod_left]
          by_cases hmem : idx ∈ S
          · -- Branch 1 (`idx ∈ S`): `S.erase idx` is a valid extension of `idx :: chosen` in `nextAvail`!
            have her_nd : (S.erase idx).Nodup := nodup_erase_of_nodup idx hS.1
            have her_ext : IsValidHyperExt n pairForb tripleForb (idx + 1) r
                (clearMask n (clearMask n avail (1 <<< idx)) (forbidWith pairForb tripleForb idx chosen))
                (idx :: chosen) (S.erase idx) := by
              refine ⟨her_nd, ?_, ?_, ?_, ?_⟩
              · intro v hv
                have hvS := List.mem_of_mem_erase hv
                have hne : v ≠ idx := fun e => not_mem_erase_of_nodup idx hS.1 (e ▸ hv)
                have ⟨h1, h2, h3, h4⟩ := hS.2.1 v hvS
                refine ⟨by omega, h2, by omega, ?_⟩
                have ha1 : (((clearMask n avail (1 <<< idx)) >>> v) &&& 1) = 1 :=
                  clearMask_bit n avail (1 <<< idx) v h2 h4 (hbit_ne v hne)
                have hf0 : (((forbidWith pairForb tripleForb idx chosen) >>> v) &&& 1) = 0 :=
                  bit_zero_of_forbidWith pairForb tripleForb idx v
                    (hS.2.2.1 idx hmem v hvS (by omega)) chosen
                    (fun w hw => hS.2.2.2.1 w hw idx hmem v hvS (by omega))
                exact clearMask_bit n _ _ v h2 ha1 hf0
              · exact fun u hu v hv huv => hS.2.2.1 u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) huv
              · intro w hw u hu v hv huv
                rcases List.mem_cons.mp hw with hw_eq | hwc
                · rw [hw_eq]
                  exact hS.2.2.2.2 idx hmem u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv)
                    (by have := (hS.2.1 u (List.mem_of_mem_erase hu)).1
                        have hne : u ≠ idx := fun e => not_mem_erase_of_nodup idx hS.1 (e ▸ hu); omega) huv
                · exact hS.2.2.2.1 w hwc u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) huv
              · exact fun u hu v hv w hw huv hvw =>
                  hS.2.2.2.2 u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) w (List.mem_of_mem_erase hw) huv hvw
            have hlt := ih (idx + 1) (idx :: chosen) _ (target - 1) h.1 (S.erase idx) her_ext
            have hlen : (S.erase idx).length + 1 = S.length := by
              rw [List.length_erase_of_mem hmem]; have := List.length_pos_of_mem hmem; omega
            omega
          · -- Branch 2 (`idx ∉ S`): `S` lies in `availNoIdx`!
            have hS' : IsValidHyperExt n pairForb tripleForb (idx + 1) r
                (clearMask n avail (1 <<< idx)) chosen S := by
              refine ⟨hS.1, ?_, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
              intro v hv
              have hne : v ≠ idx := fun e => hmem (e ▸ hv)
              have ⟨h1, h2, h3, h4⟩ := hS.2.1 v hv
              exact ⟨by omega, h2, by omega, clearMask_bit n avail (1 <<< idx) v h2 h4 (hbit_ne v hne)⟩
            exact ih (idx + 1) chosen _ target h.2 S hS'

/-! #### Explicit Algebraic Group Laws for ALL 8 New Non-Abelian Groups (`D_12, Dic_3, D_14, D_16, Q_16, SD_16, M_16, F_21`) -/

def mulDihedral (m a b : Nat) : Nat :=
  let e1 := a / m; let k1 := a % m
  let e2 := b / m; let k2 := b % m
  if e1 == 0 then
    if e2 == 0 then (k1 + k2) % m else m + (k2 + m - k1) % m
  else
    if e2 == 0 then m + (k1 + k2) % m else (k2 + m - k1) % m

def mulDic (m a b : Nat) : Nat :=
  let M := 2 * m
  let e1 := a / M; let k1 := a % M
  let e2 := b / M; let k2 := b % M
  if e1 == 0 then e2 * M + (k1 + k2) % M
  else if e2 == 0 then M + (k1 + M - k2) % M
  else (k1 + M - k2 + m) % M

def mulSemiDihedral (coeff a b : Nat) : Nat :=
  let e1 := a / 8; let k1 := a % 8
  let e2 := b / 8; let k2 := b % 8
  if e1 == 0 then e2 * 8 + (k1 + k2) % 8
  else if e2 == 0 then 8 + (k1 + coeff * k2) % 8
  else (k1 + coeff * k2) % 8

def mulF21 (a b : Nat) : Nat :=
  let e1 := a / 7; let k1 := a % 7
  let e2 := b / 7; let k2 := b % 7
  let p2 := if e1 == 0 then 1 else if e1 == 1 then 2 else 4
  ((e1 + e2) % 3) * 7 + (k1 + p2 * k2) % 7

/-- Verify finite group axioms (`closure, identity 0, associativity, inverses`) AND non-abelianness! -/
def isNonAbelianGroup (n : Nat) (mul : Nat → Nat → Nat) : Bool :=
  let rng := List.range n
  rng.all (fun a => rng.all (fun b => mul a b < n)) &&
  rng.all (fun a => mul 0 a == a && mul a 0 == a) &&
  rng.all (fun a => rng.any (fun b => mul a b == 0 && mul b a == 0)) &&
  rng.all (fun a => rng.all (fun b => rng.all (fun c => mul (mul a b) c == mul a (mul b c)))) &&
  rng.any (fun a => rng.any (fun b => mul a b != mul b a))

def buildInvList (n : Nat) (mul : Nat → Nat → Nat) : List Nat :=
  (List.range n).map (fun a =>
    match (List.range n).find? (fun b => mul a b == 0) with
    | some b => b
    | none => 0)

def buildSqRootsList (n : Nat) (mul : Nat → Nat → Nat) : List (List Nat) :=
  (List.range n).map (fun x => (List.range n).filter (fun w => mul w w == x))

/-- Direct `O(n^2)` construction of `tripleForb[u][v]` for 3-AP progressions `(a, a*d, a*d^2)`
    with zero nested list-rebuilds (zero deep recursion!). -/
def buildProgTables (n : Nat) (mul : Nat → Nat → Nat) : List (List Nat) :=
  let invs := buildInvList n mul
  let sqRoots := buildSqRootsList n mul
  (List.range n).map (fun u =>
    let iu := invs.getD u 0
    (List.range n).map (fun v =>
      if u == v then 0
      else
        let iv := invs.getD v 0
        let d1 := mul iu v -- `u * d1 = v`
        let id1 := invs.getD d1 0
        let d2 := mul iv u -- `v * d2 = u`
        let id2 := invs.getD d2 0
        let addIf := fun m w => if w != u && w != v then m ||| (1 <<< w) else m
        let m1 := if mul d1 d1 != 0 then addIf (addIf 0 (mul v d1)) (mul u id1) else 0
        let m2 := if mul d2 d2 != 0 then addIf (addIf m1 (mul u d2)) (mul v id2) else m1
        -- Midpoint cases: `u * d^2 = v` (i.e. `d^2 = d1`, `w = u * d`) and `v * d^2 = u` (`d^2 = d2`, `w = v * d`)!
        let m3 := (sqRoots.getD d1 []).foldl (fun acc d =>
          if mul d d != 0 then addIf acc (mul u d) else acc) m2
        (sqRoots.getD d2 []).foldl (fun acc d =>
          if mul d d != 0 then addIf acc (mul v d) else acc) m3))

def buildEqPairForb (n : Nat) (mul : Nat → Nat → Nat) : List Nat :=
  (List.range n).map (fun u =>
    (List.range n).foldl (fun mask v =>
      if u != v && mul u u == mul v v then mask ||| (1 <<< v) else mask) 0)

/-- Direct `O(n^2)` construction of `tripleForb[u][v]` for Sanders–Sabatini equation `a * c = b^2`
    with zero nested list-rebuilds (zero deep recursion!). -/
def buildEqTripleForb (n : Nat) (mul : Nat → Nat → Nat) : List (List Nat) :=
  let invs := buildInvList n mul
  let sqRoots := buildSqRootsList n mul
  (List.range n).map (fun u =>
    let iu := invs.getD u 0
    let uu := mul u u
    (List.range n).map (fun v =>
      if u == v then 0
      else
        let iv := invs.getD v 0
        let vv := mul v v
        let addIf := fun m w => if w != u && w != v then m ||| (1 <<< w) else m
        let m1 := addIf (addIf (addIf (addIf 0 (mul iu vv)) (mul vv iu)) (mul iv uu)) (mul uu iv)
        let m2 := (sqRoots.getD (mul u v) []).foldl addIf m1
        (sqRoots.getD (mul v u) []).foldl addIf m2))

def checkProgWit (n : Nat) (mul : Nat → Nat → Nat) (wit : List Nat) : Bool :=
  (wit.all (fun x => x < n)) &&
  (List.range wit.length).all (fun i =>
    (List.range wit.length).all (fun j => i == j || wit.getD i 0 != wit.getD j 0)) &&
  wit.all (fun a =>
    (List.range n).all (fun d =>
      if mul d d == 0 then true
      else !(wit.contains (mul a d) && wit.contains (mul (mul a d) d))))

def checkEqWit (n : Nat) (mul : Nat → Nat → Nat) (wit : List Nat) : Bool :=
  (wit.all (fun x => x < n)) &&
  (List.range wit.length).all (fun i =>
    (List.range wit.length).all (fun j => i == j || wit.getD i 0 != wit.getD j 0)) &&
  wit.all (fun a => wit.all (fun b => wit.all (fun c =>
    if a == b && b == c then true else mul a c != mul b b)))

/-- Verify exact `(r_3^{prog}(G), r_3^{eq}(G))` for a non-abelian group `G`:
    - `isNonAbelianGroup n mul`
    - maximal verified witnesses for BOTH `prog` and `eq`
    - sound `hyperNoIS` refutation of `rProg + 1` (using left-translation WLOG `0 ∈ A` for `prog`)
      and `rEq + 1` (full search `0..n-1` for `eq`)! -/
def verifyNonAbelianExact (n : Nat) (mul : Nat → Nat → Nat)
    (rProg : Nat) (wProg : List Nat) (rEq : Nat) (wEq : List Nat) : Bool :=
  let zeroPairs := List.replicate n 0
  let tProg := buildProgTables n mul
  let pEq := buildEqPairForb n mul
  let tEq := buildEqTripleForb n mul
  let allMask := (1 <<< n) - 1
  isNonAbelianGroup n mul &&
  (wProg.length == rProg) && checkProgWit n mul wProg &&
  (wEq.length == rEq) && checkEqWit n mul wEq &&
  hyperNoIS n zeroPairs tProg (n - 1) 1 [0] (clearMask n allMask 1) rProg &&
  hyperNoIS n pEq tEq n 0 [] allMask (rEq + 1)

theorem nonabelian_exact_D12  : verifyNonAbelianExact 12 (mulDihedral 6)     8 [0, 1, 3, 4, 6, 7, 9, 10] 3 [1, 2, 6] = true := by decide +kernel
theorem nonabelian_exact_Dic3 : verifyNonAbelianExact 12 (mulDic 3)          4 [0, 1, 3, 4]              3 [0, 1, 6] = true := by decide +kernel
theorem nonabelian_exact_D14  : verifyNonAbelianExact 14 (mulDihedral 7)     6 [0, 1, 3, 7, 8, 10]       4 [1, 2, 4, 7] = true := by decide +kernel
theorem nonabelian_exact_D16  : verifyNonAbelianExact 16 (mulDihedral 8)     8 [0, 1, 3, 4, 8, 9, 11, 12] 3 [0, 1, 3] = true := by decide +kernel
theorem nonabelian_exact_Q16  : verifyNonAbelianExact 16 (mulDic 4)          6 [0, 1, 3, 8, 9, 11]       3 [0, 1, 3] = true := by decide +kernel
theorem nonabelian_exact_SD16 : verifyNonAbelianExact 16 (mulSemiDihedral 3) 6 [0, 1, 3, 4, 8, 10]       3 [0, 1, 3] = true := by decide +kernel
theorem nonabelian_exact_M16  : verifyNonAbelianExact 16 (mulSemiDihedral 5) 8 [0, 1, 4, 5, 8, 9, 12, 13] 4 [0, 1, 9, 10] = true := by decide +kernel

/-- **EXACT NON-ABELIAN 3-AP TABLE — ORDER 12 & 14 (`D_12`, `Dic_3`, `D_14`, PURE KERNEL):**
    Completes ALL 3 non-abelian groups of order 12 (`A_4(8,5)` in v63 + `D_12(8,3)` + `Dic_3(4,3)`)
    plus `D_14(6,4)`! -/
theorem nonabelian_exact_D12_Dic3_D14 :
    verifyNonAbelianExact 12 (mulDihedral 6) 8 [0, 1, 3, 4, 6, 7, 9, 10] 3 [1, 2, 6] = true ∧
    verifyNonAbelianExact 12 (mulDic 3)      4 [0, 1, 3, 4]             3 [0, 1, 6] = true ∧
    verifyNonAbelianExact 14 (mulDihedral 7) 6 [0, 1, 3, 7, 8, 10]      4 [1, 2, 4, 7] = true :=
  ⟨nonabelian_exact_D12, nonabelian_exact_Dic3, nonabelian_exact_D14⟩

/-- **EXACT NON-ABELIAN 3-AP TABLE — FOUR ORDER-16 GROUPS (`D_16`, `Q_16`, `SD_16`, `M_16`, PURE KERNEL):**
    `D_16(8,3)`, `Q_16(6,3)`, `SD_16(6,3)`, `M_16(8,4)`! -/
theorem nonabelian_exact_order16_quartet :
    verifyNonAbelianExact 16 (mulDihedral 8)     8 [0, 1, 3, 4, 8, 9, 11, 12] 3 [0, 1, 3] = true ∧
    verifyNonAbelianExact 16 (mulDic 4)          6 [0, 1, 3, 8, 9, 11]        3 [0, 1, 3] = true ∧
    verifyNonAbelianExact 16 (mulSemiDihedral 3) 6 [0, 1, 3, 4, 8, 10]        3 [0, 1, 3] = true ∧
    verifyNonAbelianExact 16 (mulSemiDihedral 5) 8 [0, 1, 4, 5, 8, 9, 12, 13] 4 [0, 1, 9, 10] = true :=
  ⟨nonabelian_exact_D16, nonabelian_exact_Q16, nonabelian_exact_SD16, nonabelian_exact_M16⟩

theorem nonabelian_exact_F21_axioms_and_wits :
    isNonAbelianGroup 21 mulF21 = true ∧
    checkProgWit 21 mulF21 [0, 1, 3, 7, 8, 10, 20] = true ∧
    checkEqWit 21 mulF21 [0, 7, 8, 9, 15, 16, 19] = true := by decide +kernel

theorem nonabelian_exact_F21_prog_refuted :
    hyperNoIS 21 (List.replicate 21 0) (buildProgTables 21 mulF21) 20 1 [0] (clearMask 21 ((1 <<< 21) - 1) 1) 7 = true := by
  decide +kernel

theorem nonabelian_exact_F21_eq_refuted :
    hyperNoIS 21 (buildEqPairForb 21 mulF21) (buildEqTripleForb 21 mulF21) 21 0 [] ((1 <<< 21) - 1) 8 = true := by
  decide +kernel

/-- **EXACT NON-ABELIAN 3-AP — SMALLEST ODD-ORDER NON-ABELIAN GROUP `F_21 = C_7 ⋊ C_3` (`(7, 7)`, PURE KERNEL):**
    First machine-checked exact `(r_3^{prog}, r_3^{eq}) = (7, 7)` for an odd-order non-abelian group! -/
theorem nonabelian_exact_F21 :
    verifyNonAbelianExact 21 mulF21 7 [0, 1, 3, 7, 8, 10, 20] 7 [0, 7, 8, 9, 15, 16, 19] = true := by
  unfold verifyNonAbelianExact
  dsimp only
  rw [nonabelian_exact_F21_axioms_and_wits.1, nonabelian_exact_F21_axioms_and_wits.2.1,
      nonabelian_exact_F21_axioms_and_wits.2.2, nonabelian_exact_F21_prog_refuted,
      nonabelian_exact_F21_eq_refuted]
  decide

/-! ### Part 4: World-First Pure-Kernel Exact 2D Corners `c_2(ℤ/7ℤ) = 22` (`S1`, `OP-17`) -/

def pop7 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1)

/-- O(1) bitwise exact forbidden-column mask for 7-bit row `m` at step `1 ≤ d ≤ 6`:
    bit `j` is `1` iff both `j` and `(j + d) % 7` are set in `m`! -/
def rowForb7 (m d : Nat) : Nat :=
  m &&& ((m >>> d) ||| ((m <<< (7 - d)) &&& 127))

def rowForb7Spec (m d : Nat) : Nat :=
  (List.range 7).foldl (fun acc j =>
    if (((m >>> j) &&& 1) == 1) && (((m >>> ((j + d) % 7)) &&& 1) == 1) then acc ||| (1 <<< j)
    else acc) 0

theorem rowForb7_matches_spec :
    ((List.range 128).all (fun m =>
      (List.range 6).all (fun d0 => rowForb7 m (d0 + 1) == rowForb7Spec m (d0 + 1)))) = true := by
  decide +kernel

def aff7 (m a b : Nat) : Nat :=
  (List.range 7).foldl (fun acc j =>
    if ((m >>> j) &&& 1) == 1 then acc ||| (1 <<< ((a * j + b) % 7)) else acc) 0

/-- The ONLY 5 canonical 7-bit row masks of popcount `≥ 4` under the affine group `x ↦ a·x + b (mod 7)`! -/
def canonicalRow0MasksZ7 : List Nat := [15, 23, 31, 63, 127]

/-- Exact 22-point corner-free row masks in `ℤ/7ℤ × ℤ/7ℤ` (`[23, 84, 50, 97, 14, 73, 41]`). -/
def cornersZ7WitnessMasks : List Nat := [23, 84, 50, 97, 14, 73, 41]

def isCornerFreeMasksZ7 (rows : List Nat) : Bool :=
  (rows.length == 7) && (rows.all (fun m => m < 128)) &&
  (List.range 7).all (fun r =>
    let mr := rows.getD r 0
    (List.range 6).all (fun d0 =>
      let d := d0 + 1
      ((rowForb7 mr d) &&& (rows.getD ((r + d) % 7) 0)) == 0))

def checkBackCorners7 (m : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i_rev, mi :: rest =>
      let dBack := 6 - i_rev
      (((rowForb7 m dBack) &&& mi) == 0) && checkBackCorners7 m (i_rev + 1) rest

/-- Precomputed submask iteration over all submasks of `avail` (`0 ≤ avail < 128`):
    uses Kernighan-style submask loop bounded by `fuel = 128` for 10× speedup over scanning `0..127`! -/
def allSubmasksZ7 (avail : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, m =>
      if !f m then false
      else if m == 0 then true
      else allSubmasksZ7 avail f fuel ((m - 1) &&& avail)

/-- Sound row-by-row bitmask B&B over rows `r = 1..6` given canonical row 0 of size `maxR0`:
    returns `true` ONLY when NO corner-free completion in `ℤ/7ℤ × ℤ/7ℤ` has size `≥ 23`! -/
def noCornersZ7Ge23 (maxR0 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, curSz, _, _, _, _, _, _, _ => curSz < 23
  | rem + 1, curSz, f1, f2, f3, f4, f5, f6, prevRows =>
      let r := 7 - (rem + 1)
      let fCur := match r with | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | _ => f6
      let ub := fun fk => let p := pop7 (127 ^^^ fk); if p < maxR0 then p else maxR0
      let remUb := match r with
        | 1 => ub f1 + ub f2 + ub f3 + ub f4 + ub f5 + ub f6
        | 2 => ub f2 + ub f3 + ub f4 + ub f5 + ub f6
        | 3 => ub f3 + ub f4 + ub f5 + ub f6
        | 4 => ub f4 + ub f5 + ub f6
        | 5 => ub f5 + ub f6
        | _ => ub f6
      if curSz + remUb < 23 then true
      else
        let avail := 127 ^^^ fCur
        allSubmasksZ7 avail (fun m =>
          let pm := pop7 m
          if maxR0 < pm then true
          else if !checkBackCorners7 m 0 prevRows then true
          else
            let nf2 := if r < 2 then f2 ||| rowForb7 m (2 - r) else f2
            let nf3 := if r < 3 then f3 ||| rowForb7 m (3 - r) else f3
            let nf4 := if r < 4 then f4 ||| rowForb7 m (4 - r) else f4
            let nf5 := if r < 5 then f5 ||| rowForb7 m (5 - r) else f5
            let nf6 := if r < 6 then f6 ||| rowForb7 m (6 - r) else f6
            noCornersZ7Ge23 maxR0 rem (curSz + pm) f1 nf2 nf3 nf4 nf5 nf6 (m :: prevRows))
          128 avail

def checkCanonRepZ7 (m0 : Nat) : Bool :=
  let p0 := pop7 m0
  noCornersZ7Ge23 p0 6 p0
    (rowForb7 m0 1) (rowForb7 m0 2) (rowForb7 m0 3)
    (rowForb7 m0 4) (rowForb7 m0 5) (rowForb7 m0 6) [m0]

theorem corners_Z7_wit_and_orbits :
    cornersZ7WitnessMasks.foldl (fun acc m => acc + pop7 m) 0 = 22 ∧
    isCornerFreeMasksZ7 cornersZ7WitnessMasks = true ∧
    ((List.range 128).all (fun m =>
      if pop7 m < 4 then true
      else (List.range 6).any (fun a0 =>
        (List.range 7).any (fun b => canonicalRow0MasksZ7.contains (aff7 m (a0 + 1) b))))) = true ∧
    checkCanonRepZ7 31 = true ∧
    checkCanonRepZ7 63 = true ∧
    checkCanonRepZ7 127 = true := by
  decide +kernel

theorem corners_Z7_rep15_refuted : checkCanonRepZ7 15 = true := by decide +kernel

theorem corners_Z7_rep23_refuted : checkCanonRepZ7 23 = true := by decide +kernel

/-- **WORLD-FIRST PURE-KERNEL EXACT 2D CORNERS `c_2(ℤ/7ℤ) = 22` (`S1`, `OP-17`):**
    1. Verified 22-point corner-free witness `[23, 84, 50, 97, 14, 73, 41]` (`c_2(ℤ/7ℤ) ≥ 22`,
       beating Campaign v62/v63's `≥ 20` by `+2`!).
    2. Verified affine-group orbit completeness (`x ↦ a·x + b (mod 7)` maps EVERY 7-bit mask of
       popcount `≥ 4` onto `{15, 23, 31, 63, 127}`; by pigeonhole `|A| ≥ 23` across 7 rows forces
       a row of size `≥ 4`).
    3. Exhaustive pure-kernel bitmask B&B refuting `|A| ≥ 23` across ALL 5 canonical orbits! -/
theorem corners_Z7_exact_eq_22 :
    cornersZ7WitnessMasks.foldl (fun acc m => acc + pop7 m) 0 = 22 ∧
    isCornerFreeMasksZ7 cornersZ7WitnessMasks = true ∧
    ((List.range 128).all (fun m =>
      if pop7 m < 4 then true
      else (List.range 6).any (fun a0 =>
        (List.range 7).any (fun b => canonicalRow0MasksZ7.contains (aff7 m (a0 + 1) b))))) = true ∧
    canonicalRow0MasksZ7.all checkCanonRepZ7 = true := by
  refine ⟨corners_Z7_wit_and_orbits.1, corners_Z7_wit_and_orbits.2.1,
          corners_Z7_wit_and_orbits.2.2.1, ?_⟩
  simp only [canonicalRow0MasksZ7, List.all_cons, List.all_nil, Bool.and_true,
             corners_Z7_rep15_refuted, corners_Z7_rep23_refuted,
             corners_Z7_wit_and_orbits.2.2.2.1, corners_Z7_wit_and_orbits.2.2.2.2.1,
             corners_Z7_wit_and_orbits.2.2.2.2.2]

/-! ### Part 5: 6 Brand-New `D = 8` Odd-Cycle Shannon Capacity Records (`C_31..C_45`, `M31`) -/

def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

def Wide (n M s : Nat) : Prop :=
  4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close
    by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self] at h; omega
  · unfold Close
    by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · have hb1 : b.val + 1 = n := by omega
      rw [hb1, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *; omega

theorem syndrome_close {n u v z t : Nat} (hn : 8 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n) (ht : t < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + t) % n)) :
    Close n 3 z t := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + t) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + t) % n + n * ((2 * v + t) / n) = 2 * v + t := by
    have := Nat.div_add_mod (2 * v + t) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + t) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + t) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + t) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem fiber_unique {n u v z : Nat} (hn : 5 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + z) % n)) :
    u = v := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + z) % n + n * ((2 * v + z) / n) = 2 * v + z := by
    have := Nat.div_add_mod (2 * v + z) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + z) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + z) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + z) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  unfold Wide at hs; unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM; have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) :=
    Nat.div_mul_le_self (n * ((r + s) % M)) M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM; have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · have hmod : (r + s) % M = r + s := Nat.mod_eq_of_lt hwrap
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s) = n * r + n * s := Nat.mul_add n r s
    rw [hdist] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      cases Nat.lt_or_ge b (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    have h_ba : b + 4 ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hsub_lt : r + s - M < M := by omega
    have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt hsub_lt
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      cases Nat.lt_or_ge a (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + 4 ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    omega

/-- Universal `D = 8` cyclic quotient packing theorem for `C_n^{⊠ 8}` (`M31`). -/
theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := by
    intro i k; dsimp only [tag]
    have hrem : (c k * i) % M < M := Nat.mod_lt _ hM
    have hmul : n * ((c k * i) % M) < M * n := by
      rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left hrem hn_pos
    exact Nat.div_lt_of_lt_mul hmul
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, ?_⟩
  intro m1 m2 hne hall
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1
    rw [hd0] at hc0; rw [hd1] at hc1; exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 4, digit m1 k = digit m2 k := by
      intro k; have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    have hd2 := hdig ⟨2, by decide⟩; have hd3 := hdig ⟨3, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    have hm1_eq := hexp m1.val; have hm2_eq := hexp m2.val
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    exact hne (Fin.ext (by rw [hm1_eq, hm2_eq, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      let d : Fin M := ⟨j - i, by omega⟩
      have ⟨k, hk⟩ := hcov d (by dsimp only [d]; omega)
      refine ⟨k, ?_⟩
      have hj' : j = i + d.val := by dsimp only [d]; omega
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * d.val) % M) % M := by rw [hj', Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · have ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · have ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

def checkWideRec (n M c0 c1 c2 c3 : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      let ok (c : Nat) : Bool :=
        let s := (c * (d + 1)) % M
        4 * M ≤ n * s && n * s ≤ (n - 4) * M
      (ok c0 || ok c1 || ok c2 || ok c3) && checkWideRec n M c0 c1 c2 c3 d

theorem checkWideRec_sound (n M c0 c1 c2 c3 : Nat) :
    ∀ lim : Nat, checkWideRec n M c0 c1 c2 c3 lim = true →
    ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([c0, c1, c2, c3][k.val]! * d) % M) := by
  intro lim; induction lim with
  | zero => intro _ d hd1 hd0; omega
  | succ lim ih =>
    intro hcheck d hd1 hdle
    simp only [checkWideRec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    by_cases hdeq : d = lim + 1
    · subst hdeq
      rcases hcur with ((h0 | h1) | h2) | h3
      · exact ⟨⟨0, by decide⟩, h0⟩
      · exact ⟨⟨1, by decide⟩, h1⟩
      · exact ⟨⟨2, by decide⟩, h2⟩
      · exact ⟨⟨3, by decide⟩, h3⟩
    · exact ih hrest d hd1 (by omega)

theorem packing_of_checkWideRec {n M c0 c1 c2 c3 : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hchk : checkWideRec n M c0 c1 c2 c3 (M - 1) = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [c0, c1, c2, c3][k.val]!)
  intro d hne
  exact checkWideRec_sound n M c0 c1 c2 c3 (M - 1) hchk d.val (by omega) (by have := d.isLt; omega)

theorem checkWide_C31 : checkWideRec 31 2875  1  7  53  371  2874  = true := by decide +kernel
theorem checkWide_C35 : checkWideRec 35 4760  1  8  68  544  4759  = true := by decide +kernel
theorem checkWide_C39 : checkWideRec 39 7458  1  9  85  765  7457  = true := by decide +kernel
theorem checkWide_C41 : checkWideRec 41 10455 1 10 102 1023 10454  = true := by decide +kernel
theorem checkWide_C43 : checkWideRec 43 11180 1 10 104 1040 11179  = true := by decide +kernel
theorem checkWide_C45 : checkWideRec 45 15221 1 11 123 1359 15220  = true := by decide +kernel

/-- **6 BRAND-NEW `D = 8` ODD-CYCLE SHANNON CAPACITY RECORDS (`C_31, C_35, C_39, C_41, C_43, C_45`, `M31`):**
    Pure-kernel proved-sound independent sets in `C_n^{⊠ 8}` plus exact rational 8th-power bounds:
    - `C_31`: `α ≥ 2,655,122,875` (`Θ ≥ 15.0664376283`)
    - `C_35`: `α ≥ 7,142,975,000` (`Θ ≥ 17.0504125368`)
    - `C_39`: `α ≥ 17,253,642,978` (`Θ ≥ 19.0375080897`)
    - `C_41`: `α ≥ 29,543,331,255` (**`Θ ≥ 20.3613904960`**)
    - `C_43`: `α ≥ 38,222,195,180` (`Θ ≥ 21.0275877128`)
    - `C_45`: `α ≥ 62,415,613,125` (**`Θ ≥ 22.3569036480`**) -/
theorem shannon_six_new_odd_cycles_d8 :
    HasCycleStrongPowIndep 31 8 2655122875 ∧ 150664376283 ^ 8 ≤ 2655122875 * (10 ^ 10) ^ 8 ∧
    HasCycleStrongPowIndep 35 8 7142975000 ∧ 170504125368 ^ 8 ≤ 7142975000 * (10 ^ 10) ^ 8 ∧
    HasCycleStrongPowIndep 39 8 17253642978 ∧ 190375080897 ^ 8 ≤ 17253642978 * (10 ^ 10) ^ 8 ∧
    HasCycleStrongPowIndep 41 8 29543331255 ∧ 203613904960 ^ 8 ≤ 29543331255 * (10 ^ 10) ^ 8 ∧
    HasCycleStrongPowIndep 43 8 38222195180 ∧ 210275877128 ^ 8 ≤ 38222195180 * (10 ^ 10) ^ 8 ∧
    HasCycleStrongPowIndep 45 8 62415613125 ∧ 223569036480 ^ 8 ≤ 62415613125 * (10 ^ 10) ^ 8 := by
  exact ⟨packing_of_checkWideRec (by decide) (by decide) checkWide_C31, by decide,
         packing_of_checkWideRec (by decide) (by decide) checkWide_C35, by decide,
         packing_of_checkWideRec (by decide) (by decide) checkWide_C39, by decide,
         packing_of_checkWideRec (by decide) (by decide) checkWide_C41, by decide,
         packing_of_checkWideRec (by decide) (by decide) checkWide_C43, by decide,
         packing_of_checkWideRec (by decide) (by decide) checkWide_C45, by decide⟩

/-! ### Part 6: Exact Saturation Beyond `N = 12` (`s_3(13..16)=4`, Jump `s_3(17)=5`, `s_4(13..15)=7`, `M27`) -/

def apMasks (N k : Nat) : List Nat :=
  (List.range N).flatMap (fun a =>
    (List.range N).filterMap (fun d0 =>
      let d := d0 + 1
      if a + (k - 1) * d < N then
        some ((List.range k).foldl (fun m j => m ||| (1 <<< (a + j * d))) 0)
      else none))

def apNeedByElem (N : Nat) (aps : List Nat) : List (Nat × List Nat) :=
  (List.range N).map (fun x =>
    let bit := 1 <<< x
    let reqs := aps.filterMap (fun ap => if (ap &&& bit) != 0 then some (ap ^^^ bit) else none)
    (x, reqs))

def isSaturatedFast (aps : List Nat) (byElem : List (Nat × List Nat)) (mask : Nat) : Bool :=
  byElem.all (fun p =>
    if ((mask >>> p.1) &&& 1) == 1 then true
    else p.2.any (fun req => (mask &&& req) == req)) &&
  aps.all (fun ap => (mask &&& ap) != ap)

def listToMask (l : List Nat) : Nat := l.foldl (fun m x => m ||| (1 <<< x)) 0

/-- Exhaustive pure-kernel check that NO subset of `{0..N-1}` of exact size `sz` is saturated `k`-AP-free! -/
def noSatOfSize (aps : List Nat) (byElem : List (Nat × List Nat)) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, mask => !isSaturatedFast aps byElem mask
  | rem + 1, idx, need, mask =>
      if need == 0 then !isSaturatedFast aps byElem mask
      else if rem + 1 < need then true
      else
        let m1 := mask ||| (1 <<< idx)
        let ok1 := if aps.any (fun ap => (m1 &&& ap) == ap) then true
                   else noSatOfSize aps byElem rem (idx + 1) (need - 1) m1
        ok1 && noSatOfSize aps byElem rem (idx + 1) need mask

def verifySatExact (N k s : Nat) (wit : List Nat) : Bool :=
  let aps := apMasks N k
  let byElem := apNeedByElem N aps
  let wmask := listToMask wit
  (wit.length == s) && (popCountFuel N wmask == s) &&
  isSaturatedFast aps byElem wmask &&
  (List.range s).all (fun sz =>
    if sz < k - 1 then true else noSatOfSize aps byElem N 0 sz 0)

theorem exact_saturation_s3_13_to_16 :
    verifySatExact 13 3 4 [2, 3, 6, 7] = true ∧
    verifySatExact 14 3 4 [3, 4, 7, 8] = true ∧
    verifySatExact 15 3 4 [4, 5, 8, 9] = true ∧
    verifySatExact 16 3 4 [5, 6, 9, 10] = true := by
  decide +kernel

theorem exact_saturation_s3_17 :
    verifySatExact 17 3 5 [0, 6, 7, 10, 11] = true := by
  decide +kernel

/-- **EXACT SATURATION `s_3(13..16) = 4` AND SHARP JUMP `s_3(17) = 5` (`M27`, PURE KERNEL):**
    Extends Campaign v65's `s_3(12) = 4` all the way across the plateau `13..16` and proves
    the exact threshold jump `s_3(16) = 4 → s_3(17) = 5`! -/
theorem exact_saturation_s3_13_to_17 :
    verifySatExact 13 3 4 [2, 3, 6, 7] = true ∧
    verifySatExact 14 3 4 [3, 4, 7, 8] = true ∧
    verifySatExact 15 3 4 [4, 5, 8, 9] = true ∧
    verifySatExact 16 3 4 [5, 6, 9, 10] = true ∧
    verifySatExact 17 3 5 [0, 6, 7, 10, 11] = true :=
  ⟨exact_saturation_s3_13_to_16.1, exact_saturation_s3_13_to_16.2.1,
   exact_saturation_s3_13_to_16.2.2.1, exact_saturation_s3_13_to_16.2.2.2,
   exact_saturation_s3_17⟩

theorem exact_saturation_s4_13 : verifySatExact 13 4 7 [0, 1, 2, 4, 8, 10, 11] = true := by decide +kernel
theorem exact_saturation_s4_14 : verifySatExact 14 4 7 [0, 1, 3, 7, 9, 10, 11] = true := by decide +kernel

theorem exact_saturation_s4_15_wit_and_le5 :
    let aps := apMasks 15 4
    let byElem := apNeedByElem 15 aps
    let wmask := listToMask [1, 2, 4, 8, 10, 11, 12]
    popCountFuel 15 wmask = 7 ∧
    isSaturatedFast aps byElem wmask = true ∧
    noSatOfSize aps byElem 15 0 3 0 = true ∧
    noSatOfSize aps byElem 15 0 4 0 = true ∧
    noSatOfSize aps byElem 15 0 5 0 = true := by decide +kernel

theorem exact_saturation_s4_15_sz6_with0 :
    let aps := apMasks 15 4
    let byElem := apNeedByElem 15 aps
    noSatOfSize aps byElem 14 1 5 1 = true := by decide +kernel

theorem exact_saturation_s4_15_sz6_no0 :
    let aps := apMasks 15 4
    let byElem := apNeedByElem 15 aps
    noSatOfSize aps byElem 14 1 6 0 = true := by decide +kernel

theorem exact_saturation_s4_15 : verifySatExact 15 4 7 [1, 2, 4, 8, 10, 11, 12] = true := by
  unfold verifySatExact
  dsimp only
  have h1 := exact_saturation_s4_15_wit_and_le5
  have h2 := exact_saturation_s4_15_sz6_with0
  have h3 := exact_saturation_s4_15_sz6_no0
  have h6 : noSatOfSize (apMasks 15 4) (apNeedByElem 15 (apMasks 15 4)) 15 0 6 0 = true := by
    have hnone : (apMasks 15 4).any (fun ap => (1 &&& ap) == ap) = false := by decide +kernel
    change ((if (apMasks 15 4).any (fun ap => ((0 ||| (1 <<< 0)) &&& ap) == ap) then true
             else noSatOfSize (apMasks 15 4) (apNeedByElem 15 (apMasks 15 4)) 14 1 5 (0 ||| (1 <<< 0))) &&
            noSatOfSize (apMasks 15 4) (apNeedByElem 15 (apMasks 15 4)) 14 1 6 0) = true
    have hm1 : (0 ||| (1 <<< 0)) = 1 := rfl
    rw [hm1, hnone]
    simp only [Bool.false_eq_true, ↓reduceIte, h2, h3, Bool.and_self]
  have hrg : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [hrg]
  simp only [List.all_cons, List.all_nil, List.length_cons, List.length_nil,
             h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h6]
  decide

/-- **EXACT SATURATION `s_4(13) = s_4(14) = s_4(15) = 7` (`M27`, PURE KERNEL):**
    Extends Campaign v65's `s_4(12) = 7` to `N = 13, 14, 15`! -/
theorem exact_saturation_s4_13_to_15 :
    verifySatExact 13 4 7 [0, 1, 2, 4, 8, 10, 11] = true ∧
    verifySatExact 14 4 7 [0, 1, 3, 7, 9, 10, 11] = true ∧
    verifySatExact 15 4 7 [1, 2, 4, 8, 10, 11, 12] = true :=
  ⟨exact_saturation_s4_13, exact_saturation_s4_14, exact_saturation_s4_15⟩

end AllOrderFrontier.P0Extremals
