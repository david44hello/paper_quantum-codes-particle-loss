/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Growth.Model
public import ParticleLoss.Nested.Statements
public import ParticleLoss.Boson.Statements
import Mathlib.Tactic

/-! # Counting the shadow of a maximal separated family -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Growth
open Finset Nested Rates
variable {q N t : ℕ}
theorem dimensions_proof (q m : ℕ) :
    Fintype.card (Sector q m) = q.choose m ∧
    Fintype.card (Boson.Occ q m) = (q+m-1).choose m :=
  ⟨Nested.sector_card q m,Boson.sector_card q m⟩

/-- No further block fits in a maximum packing. -/
theorem covering_proof (q N t : ℕ) :
    ∃ F : Finset (Sector q N), Separated.Packing F t ∧ Covers F t := by
  classical
  let choices := (univ : Finset (Finset (Sector q N))).filter (fun F => Separated.Packing F t)
  have he : ∅ ∈ choices := mem_filter.mpr ⟨mem_univ _,by simp [Separated.Packing]⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image choices Finset.card ⟨_,he⟩
  have pack := (mem_filter.mp hF).2
  refine ⟨F,pack,?_⟩
  intro B
  suffices hit : ∃ C ∈ F, N-t ≤ (C.val ∩ B.val).card by
    obtain ⟨C,hC,h⟩ := hit
    obtain ⟨Y,hy,hcard⟩ := exists_subset_card_eq h
    exact ⟨Y,mem_biUnion.mpr ⟨C,hC,mem_powersetCard.mpr
      ⟨hy.trans inter_subset_left,hcard⟩⟩,hy.trans inter_subset_right⟩
  by_contra! miss
  have hn : B ∉ F := by
    intro h
    have bad := miss B h
    rw [inter_self,B.property] at bad
    omega
  have add : Separated.Packing (insert B F) t := by
    intro C hC D hD ne
    rcases mem_insert.mp hC with rfl|hc <;> rcases mem_insert.mp hD with rfl|hd
    · exact (ne rfl).elim
    · rw [inter_comm]
      exact miss D hd
    · exact miss C hc
    · exact pack C hc D hd ne
  have h := hmax (insert B F) (mem_filter.mpr ⟨mem_univ _,add⟩)
  rw [card_insert_of_notMem hn] at h
  omega

theorem shadow_size {F : Finset (Sector q N)} {Y : Finset (Fin q)}
    (hy : Y ∈ shadow F t) : Y.card = N-t := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hy
  exact (mem_powersetCard.mp h).2

theorem cover_sets {F : Finset (Sector q N)} (ht : t ≤ N) (hc : Covers F t) :
    (univ : Finset (Fin q)).powersetCard N ⊆ (shadow F t).biUnion (extensions t) := by
  intro B hb
  have hB := mem_powersetCard_univ.mp hb
  obtain ⟨Y,hy,hs⟩ := hc ⟨B,hB⟩
  change Y ⊆ B at hs
  have he : (B \ Y).card = t := by
    rw [card_sdiff_of_subset hs,hB,shadow_size hy]
    omega
  have sub : B \ Y ⊆ Yᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  refine mem_biUnion.mpr ⟨Y,hy,mem_image.mpr ⟨B \ Y,mem_powersetCard.mpr ⟨sub,he⟩,?_⟩⟩
  exact (union_comm _ _).trans (sdiff_union_of_subset hs)

/-- Count the blocks meeting a shadow, first by the survivor set
and then by the packed block which supplied it. -/
theorem count_proof (hq : N ≤ q) (ht : t ≤ N)
    {F : Finset (Sector q N)} (hc : Covers F t) :
    q.choose (N-t) ≤ F.card * (N.choose t)^2 := by
  have s : (shadow F t).card ≤ F.card * N.choose t := by
    apply card_biUnion_le_card_mul
    intro B _
    rw [card_powersetCard,B.property,Nat.choose_symm ht]
  have c : q.choose N ≤ F.card * N.choose t * (q-(N-t)).choose t := by
    have h := card_le_card (cover_sets ht hc)
    rw [card_powersetCard,card_univ,Fintype.card_fin] at h
    refine h.trans ((card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ s))
    intro Y hy
    unfold extensions
    apply card_image_le.trans
    rw [card_powersetCard,card_compl,Fintype.card_fin,shadow_size hy]
  have eq := Nat.choose_mul (n := q) (k := N) (s := N-t) (by omega)
  rw [Nat.choose_symm ht,show N-(N-t) = t by omega] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ q-(N-t)))
  rw [← eq]
  exact (Nat.mul_le_mul_right _ c).trans_eq (by ring)

end ParticleLoss.Growth
