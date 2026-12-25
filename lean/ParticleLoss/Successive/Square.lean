/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Successive.Boson
public import ParticleLoss.SquareFree.Statements
import Mathlib.Tactic

/-! # Ordered regrouping for fermions and hard-core bosons -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Successive
open Finset Matrix ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N s t K : ℕ}

open ParticleLoss.SquareFree

theorem crossing_union_right (A F E : Finset (Fin q)) (hd : Disjoint F E) :
    crossings A (F ∪ E) = crossings A F + crossings A E := by
  unfold crossings
  rw [Finset.product_union, filter_union, card_union_of_disjoint]
  exact (Finset.disjoint_product.mpr (Or.inr hd)).mono (filter_subset _ _) (filter_subset _ _)

theorem parity_regroup (fermion : Bool) (A F E : Finset (Fin q))
    (ha : Disjoint A F) (hf : Disjoint F E) :
    parity fermion (A ∪ F) E * parity fermion A F =
    parity fermion A (F ∪ E) * parity fermion F E := by
  cases fermion
  · simp [parity]
  · simp only [parity, ↓reduceIte, crossing_union A F E ha, crossing_union_right A F E hf,
      pow_add]
    ring

theorem square_regroup (hs : s ≤ t) (ht : t ≤ N) (fermion : Bool) :
    Regroup (Nested.splitLoss q N s fermion) (Nested.splitLoss q N t fermion)
      (SquareFree.cut q (N-s) (t-s) (N-t) fermion) (SquareFree.cut q t s (t-s) fermion) := by
  intro v A F E
  rw [SquareFree.cut_apply fermion (fun Y => Nested.splitLoss q N s fermion v Y E),
    SquareFree.cut_apply fermion (fun J => Nested.splitLoss q N t fermion v A J)]
  have assoc := Finset.union_assoc A.val F.val E.val
  by_cases total : ((A.val ∪ F.val) ∪ E.val).card = N
  · have other : (A.val ∪ (F.val ∪ E.val)).card = N := by rw [← assoc,total]
    have af : (A.val ∪ F.val).card = N-s := by
      have lo := card_union_le (A.val ∪ F.val) E.val
      have hi := card_union_le A.val F.val
      rw [total,E.property] at lo
      rw [A.property,F.property] at hi
      omega
    have fe : (F.val ∪ E.val).card = t := by
      have lo := card_union_le A.val (F.val ∪ E.val)
      have hi := card_union_le F.val E.val
      rw [other,A.property] at lo
      rw [F.property,E.property] at hi
      omega
    have da := (join_disjoint (by omega : N-t+(t-s) = N-s) A F).mp af
    have df := (join_disjoint (Nat.sub_add_cancel hs) F E).mp fe
    have same : (⟨(A.val ∪ F.val) ∪ E.val,total⟩ : Sector q N) =
        ⟨A.val ∪ (F.val ∪ E.val),other⟩ := Subtype.ext assoc
    rw [dite_eq_left af, dite_eq_left fe]
    simp only [Nested.splitLoss, dite_eq_left total, dite_eq_left other, same, sign]
    let z := v ⟨A.val ∪ (F.val ∪ E.val),other⟩
    change z * parity fermion (A.val ∪ F.val) E.val * scale (N.choose s) *
        parity fermion A.val F.val * scale ((N-s).choose (t-s)) =
      z * parity fermion A.val (F.val ∪ E.val) * scale (N.choose t) *
        parity fermion F.val E.val * scale (t.choose s)
    linear_combination
      z * scale (N.choose s) * scale ((N-s).choose (t-s)) * parity_regroup fermion _ _ _ da df +
      z * parity fermion A.val (F.val ∪ E.val) * parity fermion F.val E.val * scale_regroup N hs
  · have other : (A.val ∪ (F.val ∪ E.val)).card ≠ N := by rwa [← assoc]
    split <;> split <;>
      simp only [Nested.splitLoss, dite_eq_right total, dite_eq_right other, zero_mul]

theorem square_fewer (hs : s ≤ t) (ht : t ≤ N) (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    (h : Corrects (Nested.splitLoss q N t fermion) W) :
    Corrects (Nested.splitLoss q N s fermion) W := by
  exact fewer (square_regroup hs ht fermion) (SquareFree.cut_tp (by omega) fermion)
    (SquareFree.cut_tp (Nat.sub_add_cancel hs) fermion) h

end ParticleLoss.Successive
