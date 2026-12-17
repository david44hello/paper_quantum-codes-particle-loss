/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NineGeometry.Model
import Mathlib.Tactic

/-! # Two points determine their nine-point line -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NineGeometry
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

theorem card_nine : Fintype.card Nine = 9 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (R := Three) 2 0)]
  simp [Three,ZMod.card]

theorem mem_span {x y z : V} : z ∈ through x y ↔ ∃ a : Nine, z = ray x y a := by
  simp [through,eq_comm]

theorem left (x y : V) : x ∈ through x y := mem_span.mpr ⟨0,by simp [ray]⟩
theorem right (x y : V) : y ∈ through x y := mem_span.mpr ⟨1,by simp [ray]⟩

omit [DecidableEq V] in
theorem ray_inj {x y : V} (hne : x ≠ y) : Function.Injective (ray x y) := by
  intro a b h
  exact smul_left_injective Nine (sub_ne_zero.mpr hne.symm) (add_left_cancel h)

theorem card_span {x y : V} (hne : x ≠ y) : (through x y).card = 9 := by
  rw [through,card_image_of_injective _ (ray_inj hne),card_univ,card_nine]

/-- Every line has the right size for the ten-point sheet. -/
theorem nine (i : Line V) : i.val.card = 9 := by
  obtain ⟨x,y,hne,he⟩ := i.property
  rw [he,card_span hne]

theorem span_eq (i : Line V) {x y : V} (hne : x ≠ y) (hx : x ∈ i.val)
    (hy : y ∈ i.val) : through x y = i.val := by
  refine eq_of_subset_of_card_le ?_ (by rw [nine,card_span hne])
  obtain ⟨u,v,_,he⟩ := i.property
  rw [he] at hx hy ⊢
  obtain ⟨a,rfl⟩ := mem_span.mp hx
  obtain ⟨b,rfl⟩ := mem_span.mp hy
  intro z hz
  obtain ⟨c,rfl⟩ := mem_span.mp hz
  exact mem_span.mpr ⟨a+c*(b-a),by unfold ray; module⟩

/-- The nine-point lines form a linear space. -/
theorem lines (V : Type) [AddCommGroup V] [Module Nine V] [DecidableEq V] : LineGlue.UniqueLine (fun i : Line V => i.val) := by
  intro x y hne
  refine ⟨⟨through x y,x,y,hne,rfl⟩,⟨left x y,right x y⟩,?_⟩
  intro i hi
  exact Subtype.ext (span_eq i hne hi.1 hi.2).symm

end ParticleLoss.NineGeometry
