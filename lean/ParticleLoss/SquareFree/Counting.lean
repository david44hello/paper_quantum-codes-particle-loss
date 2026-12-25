/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Model
public import ParticleLoss.Nested.Words
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem parity_unit (fermion : Bool) (Z T : Finset (Fin q)) :
    parity fermion Z T * conj (parity fermion Z T) = 1 := by
  cases fermion <;> simp [parity, ← mul_pow]

theorem parity_sq (fermion : Bool) (Z T : Finset (Fin q)) :
    parity fermion Z T * parity fermion Z T = 1 := by
  cases fermion <;> simp [parity, ← mul_pow]

theorem crossing_union (Z T S : Finset (Fin q)) (hd : Disjoint Z T) :
    crossings (Z ∪ T) S = crossings Z S + crossings T S := by
  unfold crossings
  rw [Finset.union_product, filter_union, card_union_of_disjoint]
  exact (Finset.disjoint_product.mpr (Or.inl hd)).mono (filter_subset _ _) (filter_subset _ _)

theorem crossing_swap (T S : Finset (Fin q)) (hd : Disjoint T S) :
    crossings T S + crossings S T = T.card * S.card := by
  have h : crossings S T = ((T ×ˢ S).filter fun p => ¬ p.2 < p.1).card := by
    unfold crossings
    refine Finset.card_equiv (Equiv.prodComm _ _) ?_
    rintro ⟨a,b⟩
    simp only [mem_filter, mem_product, Equiv.prodComm_apply]
    have hn : a ∈ S → b ∈ T → a ≠ b := fun ha hb =>
      (Finset.disjoint_iff_ne.mp hd b hb a ha).symm
    grind
  rw [h, crossings, card_filter_add_card_filter_not, card_product]

theorem swap_parity (fermion : Bool) (Z T S : Finset (Fin q))
    (hzt : Disjoint Z T) (hzs : Disjoint Z S) (hts : Disjoint T S) :
    parity fermion Z T * parity fermion (Z ∪ T) S =
      (if fermion then (-1 : ℂ) ^ (T.card * S.card) else 1) *
      (parity fermion Z S * parity fermion (Z ∪ S) T) := by
  cases fermion
  · simp [parity]
  · have hsq : (-1 : ℂ) ^ crossings S T * (-1 : ℂ) ^ crossings S T = 1 :=
      parity_sq true S T
    simp only [parity, ↓reduceIte, crossing_union Z T S hzt, crossing_union Z S T hzs,
      ← crossing_swap T S hts, pow_add]
    linear_combination -((-1 : ℂ) ^ crossings Z T * (-1 : ℂ) ^ crossings Z S *
      (-1 : ℂ) ^ crossings T S) * hsq

theorem subset_count (r : ℕ) (B : Finset (Fin q)) :
    (univ.filter (fun Z : Sector q r => Z.val ⊆ B)).card = B.card.choose r := by
  rw [← card_powersetCard]
  refine Finset.card_bij (fun Z _ => Z.val) ?_ ?_ ?_
  · intro Z hZ
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hZ).2,Z.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro Z hZ
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hZ
    exact ⟨⟨Z,hc⟩, mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

theorem join_disjoint (hn : r + m = n) (Z : Sector q r) (T : Sector q m) :
    (Z.val ∪ T.val).card = n ↔ Disjoint Z.val T.val := by
  rw [← card_union_eq_card_add_card, Z.property, T.property, hn]

theorem join_right (hn : r + m = n) {Z : Sector q r} {T : Sector q m} {B : Sector q n}
    (h : Z.val ∪ T.val = B.val) : T.val = B.val \ Z.val := by
  have hd := (join_disjoint hn Z T).mp (h ▸ B.property : (Z.val ∪ T.val).card = n)
  rw [← h]
  ext a
  simp only [mem_sdiff, mem_union]
  have he : a ∈ Z.val → a ∉ T.val := fun hz => Finset.disjoint_left.mp hd hz
  tauto

theorem join_left (hn : r + m = n) {Z : Sector q r} {T : Sector q m} {B : Sector q n}
    (h : Z.val ∪ T.val = B.val) : Z.val = B.val \ T.val :=
  join_right (by omega : m + r = n) ((union_comm _ _).trans h)

theorem join_opposite (hn : r + m = n) (Z : Sector q r) (T : Sector q m) :
    (Z.val ∪ T.val).card = n ↔ Z.val ⊆ univ \ T.val := by
  rw [join_disjoint hn, Finset.disjoint_left]
  simp only [Finset.subset_iff, mem_sdiff, mem_univ, true_and]

end ParticleLoss.SquareFree
