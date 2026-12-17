/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPattern.Sums
import Mathlib.Tactic

/-! # Pairs of points in one group and a singleton outside -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPattern
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.FrameCount
open ParticleLoss.FrameTests
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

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
theorem repeated {n : ℕ} (D : Data n) (h : Good D) (i j : Fin 3) (hne : i ≠ j)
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
theorem build {n : ℕ} (D : Data n) (h : Good D) : FrameAt n := by
  refine ⟨pattern D,FrameTests.complete _ ⟨?_,pairs D,stems D,repeated D h,across D h⟩⟩
  rintro (⟨i,p⟩|t)
  · exact partial_rows D h i p
  · exact full_rows D h t

end ParticleLoss.RowPattern
