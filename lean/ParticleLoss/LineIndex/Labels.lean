/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LineIndex.Coordinates
import Mathlib.Tactic

/-! # Labelling transported short lines -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineIndex
open Finset ParticleLoss.Starters ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y : Plane} {L l : Finset Plane}

/-- The short lines in the coordinate field. -/
theorem count : directions.card = 12 := by
  decide +kernel

theorem short_image (t s : Plane) (a b : Nine) :
    (short a b).image (coord t s) = small (coord t s a) (s*algebraMap Nine Plane b) := by
  rw [short,image_image,small]
  exact image_congr (fun h _ => (affine t s a b (algebraMap Three Nine h)).symm)

theorem list_iff (hs : s ≠ 0) :
    Belongs (line t s) l ↔ l ∈ directions.image (image (coord t s)) := by
  constructor
  · rintro ⟨u,v,hv,he,rfl⟩
    have hx : u ∈ line t s := by rw [he]; exact start
    have hy : u+v ∈ line t s := by rw [he]; exact finish
    obtain ⟨a,b,hb,rfl,rfl⟩ := step hx hy hv
    refine mem_image.mpr ⟨short a b,?_,short_image t s a b⟩
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,mem_erase.mpr ⟨hb,mem_univ _⟩,rfl⟩⟩
  · intro hl
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hl
    obtain ⟨a,_,hm⟩ := mem_biUnion.mp hA
    obtain ⟨b,hb,he⟩ := mem_image.mp hm
    have ne : b ≠ 0 := (mem_erase.mp hb).1
    rw [← he]
    exact ⟨_,_,mul_ne_zero hs ((map_ne_zero_iff (algebraMap Nine Plane) (algebraMap Nine Plane).injective).mpr ne),
      (reparam t s a b ne).symm, short_image t s a b⟩

/-- A free choice of twelve labels for each nine-point line. -/
theorem twelve (h : IsLine L) : Nonempty (Fin 12 ≃ Rows L) := by
  obtain ⟨t,s,hs,rfl⟩ := h
  let R := directions.image (image (coord t s))
  have hc : R.card = 12 := (card_image_of_injective _ (Finset.image_injective (inject hs))).trans count
  let e : Rows (line t s) ≃ ↥R := Equiv.subtypeEquivRight fun _ => list_iff hs
  have hf : Fintype.card (Fin 12) = Fintype.card ↥R := by rw [Fintype.card_fin,Fintype.card_coe,hc]
  exact ⟨(Fintype.equivOfCardEq hf).trans e.symm⟩

end ParticleLoss.LineIndex
