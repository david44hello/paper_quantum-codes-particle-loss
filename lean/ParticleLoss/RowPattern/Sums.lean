/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPattern.Rows
import Mathlib.Tactic

/-! # Selecting the blocks by sums and two coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPattern
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.FrameCount
open ParticleLoss.FrameTests
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

theorem special_mem (D : Data n) (t : FullRow n) (a : Fin 2) (i : Fin 3) :
    put t i (D.special a i) ∈ specialBlock D t a :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem vector_mem (D : Data n) (t : FullRow n) (i : Fin 3) (k : Double n)
    {x : Position n} (hx : x ∈ D.double i k) (j : Fin 3) :
    put t j (vector D i k x j) ∈ doubleBlock D t i k := by
  by_cases h : j = i
  · subst j
    rw [vector,ite_eq_left rfl]
    exact mem_union_left _ (mem_image_of_mem _ hx)
  · rw [vector,ite_eq_right h]
    exact companion_mem D t (Ne.symm h) k

/-- Any desired pair between two groups is obtained by shifting their spares. -/
theorem pairs {n : ℕ} (D : Data n) (i j : Fin 3) (hne : i ≠ j) (x y : Position n) :
    ∃ k, pattern D k {pt i x, pt j y} := by
  obtain ⟨t,ht,hu⟩ := prescribe i j hne (x-D.spare i j) (y-D.spare j i)
  have hh := pair_listed D t hne
  rw [pairBlock,put,put,ht,hu,add_sub_cancel,add_sub_cancel] at hh
  exact ⟨_,hh⟩

/-- The same two independent shifts work in a block through a given stem point. -/
theorem stems {n : ℕ} (D : Data n) (i j : Fin 3) (hne : i ≠ j) (x y : Position n)
    (a : Fin 2) : meets (pattern D) (pt i x) (pt j y) (.inl a) := by
  obtain ⟨t,ht,hu⟩ := prescribe i j hne (x-D.special a i) (y-D.special a j)
  refine ⟨.inr t,specialBlock D t a,⟨.inl a,rfl⟩,?_,?_,mem_insert_self _ _⟩
  · simpa only [put,ht,add_sub_cancel] using special_mem D t a i
  · simpa only [put,hu,add_sub_cancel] using special_mem D t a j

/-- For one point in every group, the required sum selects a block. -/
theorem across {n : ℕ} (D : Data n) (h : Good D) (f : Fin 3 → Position n) :
    ∃ k B, pattern D k B ∧ ∀ i, pt i (f i) ∈ B := by
  rcases h.sums (total f) with ⟨a,ha⟩ | ⟨i,k,x,hx,he⟩
  · obtain ⟨t,ht⟩ := translate _ _ ha
    refine ⟨.inr t,specialBlock D t a,⟨.inl a,rfl⟩,?_⟩
    intro i
    simpa only [put,ht] using special_mem D t a i
  · obtain ⟨t,ht⟩ := translate _ _ he
    refine ⟨.inr t,doubleBlock D t i k,⟨.inr (.inl (i,k)),rfl⟩,?_⟩
    intro j
    simpa only [put,ht] using vector_mem D t i k hx j

end ParticleLoss.RowPattern
