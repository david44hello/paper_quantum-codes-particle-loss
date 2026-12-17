/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ordered.Model
public import ParticleLoss.Successive.Square
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Ordered
open Finset Nested SquareFree
open scoped ComplexConjugate
variable {q N t : ℕ}

theorem small_crossings (i : Fin q) (L : List (Fin q)) (hi : ∀ j ∈ L, i < j) :
    crossings {i} L.toFinset = 0 := by
  unfold crossings
  rw [card_eq_zero,filter_eq_empty_iff]
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have eq : a = i := mem_singleton.mp ha
  subst a
  exact (hi b (List.mem_toFinset.mp hb)).not_gt

theorem prepend_sign (fermion : Bool) (Y : Finset (Fin q)) (i : Fin q)
    (L : List (Fin q)) (hi : ∀ j ∈ L, i < j) (hy : i ∉ Y) :
    parity fermion Y {i} * parity fermion (insert i Y) L.toFinset =
      parity fermion Y (insert i L.toFinset) := by
  have hm : i ∉ L.toFinset := fun h => (hi i (List.mem_toFinset.mp h)).ne rfl
  have hx := Successive.parity_regroup fermion Y {i} L.toFinset
    (disjoint_singleton_right.mpr hy) (disjoint_singleton_left.mpr hm)
  have hs : parity fermion {i} L.toFinset = 1 := by
    simp [parity, small_crossings i L hi]
  rw [hs, mul_one, union_comm Y {i}, singleton_union, singleton_union, mul_comm] at hx
  exact hx

/-- In increasing order only crossings of survivors and lost labels remain. -/
theorem square_product_proof (fermion : Bool) (v : Binary q) (L : List (Fin q))
    (hs : L.Pairwise (· < ·)) (Y : Finset (Fin q)) :
    square fermion v L Y = if Disjoint Y L.toFinset then
      parity fermion Y L.toFinset * v (Y ∪ L.toFinset) else 0 := by
  induction L generalizing Y with
  | nil =>
    simp [square, parity, crossings]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.pairwise_cons.mp hs
    have hm : i ∉ L.toFinset := fun h => (hi i (List.mem_toFinset.mp h)).ne rfl
    by_cases hy : i ∈ Y
    · simp [square,hy,disjoint_insert_right]
    simp only [square, ite_eq_right hy, ih hL, List.toFinset_cons]
    by_cases hd : Disjoint Y L.toFinset
    · rw [ite_eq_left (disjoint_insert_left.mpr ⟨hm,hd⟩),
        ite_eq_left (disjoint_insert_right.mpr ⟨hy,hd⟩),
        ← mul_assoc, prepend_sign fermion Y i L hi hy]
      have same : insert i Y ∪ L.toFinset = Y ∪ insert i L.toFinset := by
        ext a
        simp only [mem_union,mem_insert]
        tauto
      rw [same]
    · simp [disjoint_insert_left, disjoint_insert_right, hd]

theorem square_entry_proof (ht : t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (E : Sector q t) (Y : Sector q (N-t)) :
    splitLoss q N t fermion v Y E = scale (N.choose t) * squareImage fermion v E Y := by
  rw [squareImage, square_product_proof fermion _ _ E.val.sortedLT_sort.pairwise,
    sort_toFinset, splitLoss]
  by_cases hc : (Y.val ∪ E.val).card = N
  · have hd := (join_disjoint (Nat.sub_add_cancel ht) Y E).mp hc
    rw [ite_eq_left hd, extendSquare, dite_eq_left hc, dite_eq_left hc]
    change _ * parity fermion Y.val E.val * _ = _
    ring
  · have hd := mt (join_disjoint (Nat.sub_add_cancel ht) Y E).mpr hc
    rw [ite_eq_right hd, dite_eq_right hc, mul_zero]

end ParticleLoss.Ordered
