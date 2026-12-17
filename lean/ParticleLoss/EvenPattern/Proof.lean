/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPattern.Rows
import Mathlib.Tactic

/-! # Realizing a frame from all local tests -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPattern
open Finset ParticleLoss.EvenJoin ParticleLoss.SlotCount
open ParticleLoss.FrameTests (Partitions listed)
open ParticleLoss.ShiftParity (shift total)
variable {n : Shape}

open ParticleLoss.ShiftParity (prescribe translate)

theorem special_mem (D : Data n) (t : FullRow n) (a : Fin (stem n)) (i : Fin 3) :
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
theorem pairs {n : Shape} (D : Data n) (i j : Fin 3) (hne : i ≠ j) (x y : Position n) :
    ∃ k, pattern D k {pt i x, pt j y} := by
  obtain ⟨t,ht,hu⟩ := prescribe i j hne (x-D.spare i j) (y-D.spare j i)
  have hh := pair_listed D t hne
  rw [pairBlock,put,put,ht,hu,add_sub_cancel,add_sub_cancel] at hh
  exact ⟨_,hh⟩

/-- The same two independent shifts work in a block through a given stem point. -/
theorem stems {n : Shape} (D : Data n) (i j : Fin 3) (hne : i ≠ j) (x y : Position n)
    (a : Fin (stem n)) : meets (pattern D) (pt i x) (pt j y) (.inl a) := by
  obtain ⟨t,ht,hu⟩ := prescribe i j hne (x-D.special a i) (y-D.special a j)
  refine ⟨.inr t,specialBlock D t a,⟨.inl a,rfl⟩,?_,?_,mem_insert_self _ _⟩
  · simpa only [put,ht,add_sub_cancel] using special_mem D t a i
  · simpa only [put,hu,add_sub_cancel] using special_mem D t a j

/-- For one point in every group, the required sum selects a block. -/
theorem across {n : Shape} (D : Data n) (h : Good D) (f : Fin 3 → Position n) :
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

theorem matched (D : Data n) (i j : Fin 3) (hne : i ≠ j)
    (f : Factor n) (k l : Place n) :
    ∃ r, pattern D r (imageEdge i (D.rest i f k) ∪ imageEdge j (D.rest j f l)) := by
  have alt : ∀ i j : Fin 3, i ≠ j →
      ∃ a : Fin 3, (i = a+1 ∧ j = a+2) ∨ (i = a+2 ∧ j = a+1) := by decide
  obtain ⟨a,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := alt i j hne
  · exact ⟨.inl (a,f,l-k),k,by rw [partialCell,add_sub_cancel]⟩
  · exact ⟨.inl (a,f,k-l),l,by rw [partialCell,add_sub_cancel,union_comm]⟩

theorem transport_mem (t : FullRow n) (i : Fin 3) {A : Edge n} {x z : Position n}
    (hx : x ∈ shifted A z) (he : shift t i = z) : pt i x ∈ A.image (put t i) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨u,hu,by simp [put,he]⟩

/-- A repeated group uses a double edge, an odd edge with parity choice,
or a residual factor. -/
theorem repeated {n : Shape} (D : Data n) (h : Good D) (i j : Fin 3) (hne : i ≠ j)
    (x x' y : Position n) (hxx : x ≠ x') :
    meets (pattern D) (pt i x) (pt i x') (pt j y) := by
  rcases h.edges i x x' hxx with ⟨k,z,hx,hx'⟩ | ⟨u,k,z,hx,hx'⟩ | ⟨f,k,hx,hx'⟩
  · obtain ⟨t,ht,ht'⟩ := prescribe i j hne z (y-D.companion i k j)
    refine ⟨.inr t,doubleBlock D t i k,⟨.inr (.inl (i,k)),rfl⟩,
      mem_union_left _ (transport_mem t i hx ht),
      mem_union_left _ (transport_mem t i hx' ht),?_⟩
    simpa only [put,ht',add_sub_cancel] using companion_mem D t hne k
  · obtain ⟨t,ht,hs,b,hb,he⟩ := reach i j hne z y u (fun v => D.odd j v k)
      (fun v => h.opposite j v k)
    subst u
    exact ⟨.inr t,oddBlock D t i j k,odd_listed D t hne k,
      mem_union_left _ (transport_mem t i hx ht),
      mem_union_left _ (transport_mem t i hx' ht),
      mem_union_right _ (mem_image.mpr ⟨b,hb,by rw [put,he]⟩)⟩
  · obtain ⟨l,hl⟩ := h.partials j f y
    obtain ⟨r,hr⟩ := matched D i j hne f k l
    exact ⟨r,_,hr,mem_union_left _ (mem_image_of_mem _ hx),
      mem_union_left _ (mem_image_of_mem _ hx'),mem_union_right _ (mem_image_of_mem _ hl)⟩

/-- All frame conditions from the position, sum, factor and edge tests. -/
theorem build {n : Shape} (D : Data n) (h : Good D) : FrameAt n := by
  refine ⟨pattern D,covered _ ⟨?_,pairs D,stems D,repeated D h,across D h⟩⟩
  rintro (⟨i,p⟩|t)
  · exact partial_rows D h i p
  · exact full_rows D h t

end ParticleLoss.EvenPattern
