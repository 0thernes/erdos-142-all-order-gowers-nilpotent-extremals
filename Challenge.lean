/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-compatible statement bundle (`Challenge.lean`) for
`erdos-142-all-order-gowers-nilpotent-extremals` (v1.0.0).
Exports the 10 headline theorem statements without proof terms.
-/

import AllOrderFrontier

namespace PalomarAllOrder

open AllOrderFrontier.P3BourgainOddPrimeU3
open AllOrderFrontier.P4QuadraticEquidistributionM03
open AllOrderFrontier.P4NilBohrAndAllSNilpotent
open AllOrderFrontier.P5SingularitiesDeep
open AllOrderFrontier.P6HigherOrderDualityOS
open AllOrderFrontier.P0Extremals

def Statement_P3_AllK_NoWrap_And_Sharp_Freiman : Prop :=
  (∀ (k N P : Nat) (hk : 2 ≤ k), 2 * N - 1 ≤ P →
    ∀ (x : Fin k → Nat), (∀ j : Fin k, x j < N) →
    ∀ (d : Nat), (∀ (j : Nat) (hj : j + 1 < k),
      (x ⟨j + 1, hj⟩ : Int) % (P : Int) = ((x ⟨j, by omega⟩ : Int) + (d : Int)) % (P : Int)) →
    ∃ Δ : Int, ∀ j : Fin k, (x j : Int) = (x ⟨0, by omega⟩ : Int) + (j.val : Int) * Δ) ∧
  (∀ (k N : Nat), 1 ≤ k → 2 ≤ N →
    let P := k * (N - 1)
    ∃ (A B : List Nat),
      A.length = k ∧ B.length = k ∧
      (∀ x ∈ A, x < N) ∧ (∀ y ∈ B, y < N) ∧
      AllOrderFrontier.P3BourgainOddPrimeU3.sumListNat A % P = AllOrderFrontier.P3BourgainOddPrimeU3.sumListNat B % P ∧
      AllOrderFrontier.P3BourgainOddPrimeU3.sumListNat A ≠ AllOrderFrontier.P3BourgainOddPrimeU3.sumListNat B)

def Statement_P3_AllOddPrime_U3_Quadratic_Integration : Prop :=
  ∀ (p n : Nat) (hodd : p % 2 = 1) (φ : Vec p n → Nat)
    (M : Fin n → Fin n → Nat) (c : Vec p n → Nat),
    (∀ x h : Vec p n, φ (vecAdd x h) % p = (φ x + bilinForm M h x + c h) % p) →
    let hp : 0 < p := by omega
    let inv2 := (p + 1) / 2
    let z := vecZero p n hp
    let L : Vec p n → Nat := fun x => modSub p (c x) (inv2 * bilinForm M x x)
    (∀ x : Vec p n, φ x % p = (φ z + inv2 * bilinForm M x x + L x) % p) ∧
    (∀ x y : Vec p n, L (vecAdd x y) % p = (L x + L y) % p)

def Statement_P4_ZeroComplex_GreenTao_And_KazhdanZiegler : Prop :=
  (∀ {V : Type} [DecidableEq V] (G : FinAbSpace V) (p S : Nat), G.elems.length = p * S →
    ∀ (Q : V → Fin p) (inKer : V → Bool),
    (∀ h : V, inKer h = false →
      (G.elems.filter (fun x => Q (G.add x h) == Q x)).length = S) →
    let K := (G.elems.filter inKer).length
    let Vsz := G.elems.length
    p * AllOrderFrontier.P4QuadraticEquidistributionM03.sumListNat (List.finRange p)
          (fun c => levelCard G Q c * levelCard G Q c) ≤
      Vsz * Vsz + (p - 1) * K * Vsz ∧
    ∀ c : Fin p,
      ((p : Int) * (levelCard G Q c : Int) - (Vsz : Int)) *
      ((p : Int) * (levelCard G Q c : Int) - (Vsz : Int)) ≤
      (p : Int) * ((p - 1 : Nat) : Int) * (K : Int) * (Vsz : Int)) ∧
  (∀ (d2 d1 R : Nat) (rankStep : Nat → Nat → Bool),
    ∃ (steps d1' d2' : Nat),
      steps ≤ d2 ∧ d2' + steps = d2 ∧ d1' ≤ d1 + 2 * steps * R ∧
      (d2' = 0 ∨ rankStep d1' d2' = true))

def Statement_P4_AllS_UT_Exact_Nilpotency_Class : Prop :=
  (∀ (s : Nat) (g : Mat (s + 1)), IsUT g →
    ∀ (hs : List (Mat (s + 1))), (∀ h ∈ hs, IsUT h) → hs.length = s →
    iterComm g hs = matId (s + 1)) ∧
  (∀ (s : Nat), 1 ≤ s →
    ∃ (g : Mat (s + 1)) (ls : List (Mat (s + 1))),
      IsUT g ∧ (∀ h ∈ ls, IsUT h) ∧ ls.length = s - 1 ∧
      iterComm g ls = elemTransv ⟨0, by omega⟩ ⟨s, by omega⟩ ∧
      iterComm g ls ≠ matId (s + 1))

def Statement_P5_AllOrder_Gowers_Strict_Separation : Prop :=
  ∀ s : Nat,
    (∀ (x : F2Vec s) (hs : Fin (s + 1) → F2Vec s),
      cubeProdF2 (s + 1) (monomPhase s) x hs = 1) ∧
    (∃ (x : F2Vec s) (hs : Fin s → F2Vec s),
      cubeProdF2 s (monomPhase s) x hs = -1) ∧
    (∀ (x : F2Vec s) (hs : Fin s → F2Vec s),
      cubeProdF2 s (monomPhase s) x hs = 1 ∨ cubeProdF2 s (monomPhase s) x hs = -1)

def Statement_P5_Freiman_PET_And_AllP_Behrend_Lock : Prop :=
  (∀ (A : List Int), StrictSorted A → 2 ≤ A.length →
    2 * A.length - 1 ≤ (sumsetList A).length ∧
    ((sumsetList A).length = 2 * A.length - 1 ↔ IsAPList A)) ∧
  (∀ (next : PETState → PETState),
    (∀ s : PETState, 2 ≤ s.maxDeg → PETStep s (next s)) →
    ∀ s : PETState, ∃ T : Nat, (iterN next T s).maxDeg ≤ 1) ∧
  (∀ (p : Nat), 2 ≤ p → ∀ (a b : Nat), b ≤ a →
    2 * a ^ p + p * (p - 1) * a ^ (p - 2) * b ^ 2 ≤ (a + b) ^ p + (a - b) ^ p)

def Statement_P6_AllOrder_Gowers_Dual_And_Orthogonal_OS : Prop :=
  (∀ {N : Nat} (s : Nat) (f : Fin N → Int), ip f (gowersDual s f) = gowersUsPow s f) ∧
  (∀ {N : Nat} (f v : Fin N → Int),
    let D := l2Sq v
    let c := ip f v
    let r := orthoResid f v
    ip r v = 0 ∧ l2Sq r + D * (c * c) = (D * D) * l2Sq f) ∧
  (∀ (E0 δ : Nat), 0 < δ → ∀ (E : Nat → Nat) (isUniform : Nat → Prop),
    E 0 ≤ E0 → (∀ t : Nat, ¬ isUniform t → E (t + 1) + δ ≤ E t) →
    ∃ t : Nat, t * δ ≤ E0 ∧ isUniform t)

def Statement_P0_Corners_Z7_Exact_22 : Prop :=
  cornersZ7WitnessMasks.foldl (fun acc m => acc + pop7 m) 0 = 22 ∧
  isCornerFreeMasksZ7 cornersZ7WitnessMasks = true ∧
  ((List.range 128).all (fun m =>
    if pop7 m < 4 then true
    else (List.range 6).any (fun a0 =>
      (List.range 7).any (fun b => canonicalRow0MasksZ7.contains (aff7 m (a0 + 1) b))))) = true ∧
  canonicalRow0MasksZ7.all checkCanonRepZ7 = true

def Statement_P0_Paley_269_317_And_Cubic_Sarkozy : Prop :=
  (verifyPaleyExact 269 2 8 [0, 2, 10, 12, 29, 124, 157, 252] = true ∧
   verifyPaleyExact 277 2 8 [0, 2, 8, 26, 46, 140, 145, 151] = true ∧
   verifyPaleyExact 281 3 7 [0, 3, 6, 27, 30, 54, 260] = true ∧
   verifyPaleyExact 293 2 8 [0, 2, 5, 7, 34, 108, 110, 113] = true ∧
   verifyPaleyExact 313 5 8 [0, 5, 10, 47, 61, 141, 188, 250] = true ∧
   verifyPaleyExact 317 2 9 [0, 2, 5, 19, 22, 52, 74, 93, 211] = true) ∧
  (∀ (p : Nat), IsPrimeNat p → p % 3 = 2 →
    (∀ y : Nat, (y ^ ((2 * p - 1) / 3)) ^ 3 % p = y % p) ∧
    (∀ (A : List Nat), A.Nodup → (∀ x ∈ A, x < p) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ∃ z : Nat, z % p ≠ 0 ∧ (z ^ 3) % p = (x + p - y) % p) →
      A.length ≤ 1)) ∧
  (verifyCubeExact 7  2 3 [0, 2, 4] = true ∧
   verifyCubeExact 13 2 4 [0, 2, 4, 6] = true ∧
   verifyCubeExact 19 2 4 [0, 2, 4, 6] = true ∧
   verifyCubeExact 31 3 6 [0, 3, 6, 12, 17, 24] = true ∧
   verifyCubeExact 37 2 7 [0, 2, 4, 7, 9, 22, 24] = true ∧
   verifyCubeExact 43 3 7 [0, 3, 6, 9, 12, 15, 18] = true ∧
   verifyCubeExact 61 2 8 [0, 2, 4, 6, 16, 21, 46, 51] = true ∧
   verifyCubeExact 67 2 8 [0, 2, 4, 6, 23, 35, 39, 41] = true ∧
   verifyCubeExact 73 2 8 [0, 2, 4, 6, 35, 37, 39, 41] = true)

def Statement_P0_NonAbelian_8Groups_Shannon6_And_Sat : Prop :=
  (verifyNonAbelianExact 12 (mulDihedral 6)     8 [0, 1, 3, 4, 6, 7, 9, 10] 3 [1, 2, 6] = true ∧
   verifyNonAbelianExact 12 (mulDic 3)          4 [0, 1, 3, 4]              3 [0, 1, 6] = true ∧
   verifyNonAbelianExact 14 (mulDihedral 7)     6 [0, 1, 3, 7, 8, 10]       4 [1, 2, 4, 7] = true ∧
   verifyNonAbelianExact 16 (mulDihedral 8)     8 [0, 1, 3, 4, 8, 9, 11, 12] 3 [0, 1, 3] = true ∧
   verifyNonAbelianExact 16 (mulDic 4)          6 [0, 1, 3, 8, 9, 11]       3 [0, 1, 3] = true ∧
   verifyNonAbelianExact 16 (mulSemiDihedral 3) 6 [0, 1, 3, 4, 8, 10]       3 [0, 1, 3] = true ∧
   verifyNonAbelianExact 16 (mulSemiDihedral 5) 8 [0, 1, 4, 5, 8, 9, 12, 13] 4 [0, 1, 9, 10] = true ∧
   verifyNonAbelianExact 21 mulF21              7 [0, 1, 3, 7, 8, 10, 20]   7 [0, 7, 8, 9, 15, 16, 19] = true) ∧
  (HasCycleStrongPowIndep 31 8 2655122875 ∧ 150664376283 ^ 8 ≤ 2655122875 * (10 ^ 10) ^ 8 ∧
   HasCycleStrongPowIndep 35 8 7142975000 ∧ 170504125368 ^ 8 ≤ 7142975000 * (10 ^ 10) ^ 8 ∧
   HasCycleStrongPowIndep 39 8 17253642978 ∧ 190375080897 ^ 8 ≤ 17253642978 * (10 ^ 10) ^ 8 ∧
   HasCycleStrongPowIndep 41 8 29543331255 ∧ 203613904960 ^ 8 ≤ 29543331255 * (10 ^ 10) ^ 8 ∧
   HasCycleStrongPowIndep 43 8 38222195180 ∧ 210275877128 ^ 8 ≤ 38222195180 * (10 ^ 10) ^ 8 ∧
   HasCycleStrongPowIndep 45 8 62415613125 ∧ 223569036480 ^ 8 ≤ 62415613125 * (10 ^ 10) ^ 8) ∧
  (verifySatExact 13 3 4 [2, 3, 6, 7] = true ∧
   verifySatExact 14 3 4 [3, 4, 7, 8] = true ∧
   verifySatExact 15 3 4 [4, 5, 8, 9] = true ∧
   verifySatExact 16 3 4 [5, 6, 9, 10] = true ∧
   verifySatExact 17 3 5 [0, 6, 7, 10, 11] = true ∧
   verifySatExact 13 4 7 [0, 1, 2, 4, 8, 10, 11] = true ∧
   verifySatExact 14 4 7 [0, 1, 3, 7, 9, 10, 11] = true ∧
   verifySatExact 15 4 7 [1, 2, 4, 8, 10, 11, 12] = true)

end PalomarAllOrder
