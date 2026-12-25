/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Classes
import Mathlib.Tactic

/-! # The obstruction at order seven -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Hanani
open Finset Families Links
variable {q K : ℕ} {D : Blocks q K} {r : Fin K}

/-- A triple from a different class has at most one point per block.
If its points are all covered, the class has at least three blocks. -/
theorem crossing (d : Uniform D 3 2) {k l : Fin K} (ne : k ≠ l)
    {C : Finset (Fin q)} (hc : D l C) (cover : ∀ i ∈ C, Through D 3 i k) :
    3 ≤ classSize D k 3 := by
  classical
  let F := univ.filter fun B : Finset (Fin q) => D k B ∧ B.card = 3
  let b := fun i => if hi : i ∈ C then (cover i hi).choose else ∅
  have hb (i) (hi : i ∈ C) : D k (b i) ∧ (b i).card = 3 ∧ i ∈ b i := by
    simp only [b, dite_eq_left hi]
    exact (cover i hi).choose_spec
  have inj : Set.InjOn b C := by
    intro i hi j hj he
    by_contra hn
    have sub : ({i,j} : Finset (Fin q)) ⊆ b i := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨(hb i hi).2.2, he.symm ▸ (hb j hj).2.2⟩
    have sub' : ({i,j} : Finset (Fin q)) ⊆ C :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    have eq : (k,b i) = (l,C) :=
      (d.steiner {i,j} (by simp [hn])).unique
        ⟨(hb i hi).1,(hb i hi).2.1,sub⟩ ⟨hc,d.size l C hc,sub'⟩
    exact ne (congrArg Prod.fst eq)
  change 3 ≤ F.card
  rw [← d.size l C hc]
  exact card_le_card_of_injOn b
    (fun i hi => mem_filter.mpr ⟨mem_univ _,(hb i hi).1,(hb i hi).2.1⟩) inj

/-- A class with two triples and one hole forces every triple of
any other class through the same point. -/
theorem forces_point (h : Resolution D r) {k l : Fin K} (hk : k ≠ r)
    (small : classSize D k 3 < 3) (ne : k ≠ l) : classSize D l 3 ≤ 1 := by
  classical
  obtain ⟨x, _, only⟩ := h.almost k hk
  have contains (C) (hc : D l C) : x ∈ C := by
    by_contra hx
    apply small.not_ge
    apply crossing h.sts ne hc
    intro i hi
    by_contra hn
    exact hx (only i hn ▸ hi)
  unfold classSize
  apply card_le_one.mpr
  intro B hb C hc
  have db := (mem_filter.mp hb).2.1
  have dc := (mem_filter.mp hc).2.1
  exact h.sts.packing l B C db dc x (contains B db) (contains C dc)

theorem seven_proof : ¬ Present 7 := by
  rintro ⟨m, F, a, h⟩
  have num : m = 4 := by have := h.count; omega
  have many : 1 < (univ.erase a).card := by simp [num]
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp many
  have nk := (mem_erase.mp hk).1
  have nl := (mem_erase.mp hl).1
  have sk := (sizes_proof h).2 k nk
  have sl := (sizes_proof h).2 l nl
  have := forces_point h nk (by omega) ne
  omega

end ParticleLoss.Hanani
