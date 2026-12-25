/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixFrame.Model
import Mathlib.Tactic

/-! # A finite criterion for the partial partitions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SixFrame
open Finset Starter HananiFrame
variable {X G : Type} [Fintype X]
theorem mem_cell {u : Colors X} {i : X} {x y : Point X} :
    y ∈ cell u i x ↔ u i y = u i x := by simp [cell]

theorem at_point {u : Colors X} {i : X} {B : Finset (Point X)}
    (hb : rows u i B) {x : Point X} (hx : x ∈ B) :
    u i x ≠ 0 ∧ B = cell u i x := by
  obtain ⟨y,hy,rfl⟩ := hb
  have he := mem_cell.mp hx
  refine ⟨he.symm ▸ hy,?_⟩
  ext z
  rw [mem_cell,mem_cell,he]

theorem certify_proof {g : X → G} {u : Colors X} (h : Test g u) :
    Frame g (rows u) := by
  constructor
  · rintro i _ ⟨x,hx,rfl⟩
    exact h.size i x hx
  · intro i B hb x hx
    exact (h.support i x).mp (at_point hb hx).1
  · intro i x hx
    exact ⟨cell u i x,⟨⟨x,(h.support i x).mpr hx,rfl⟩,mem_cell.mpr rfl⟩,
      fun _ hc => (at_point hc.1 hc.2).2⟩
  · intro i B hb b c x y hx hy he
    obtain ⟨hn,rfl⟩ := at_point hb hx
    exact h.distinct i b c x y hn (mem_cell.mp hy).symm he
  · intro b c x y ne
    obtain ⟨i,⟨hi,he⟩,hu⟩ := h.cross b c x y ne
    refine ⟨(i,cell u i (some (b,x))),
      ⟨⟨_,hi,rfl⟩,mem_cell.mpr rfl,mem_cell.mpr he.symm⟩,?_⟩
    rintro ⟨j,B⟩ ⟨hb,hx,hy⟩
    obtain ⟨nz,eq⟩ := at_point hb hx
    change B = cell u j (some (b,x)) at eq
    subst B
    obtain rfl := hu j ⟨nz,(mem_cell.mp hy).symm⟩
    rfl

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem check_proof : Test Prod.fst colors := by
  constructor
  · decide +kernel
  · intro i x
    rcases x with _ | ⟨b,y⟩
    · simp [colors,outside]
    · change colors i (some (b,y)) ≠ 0 ↔ y.1 ≠ i.1
      revert i b y
      decide +kernel
  · rintro i b c ⟨a,x⟩ ⟨d,y⟩ hn he ha
    change a = d at ha
    subst d
    suffices h : ∀ i : Index, ∀ b c : Bool, ∀ a : Fin 6, ∀ x y : Fin 3,
        colors i (some (b,(a,x))) ≠ 0 →
        colors i (some (b,(a,x))) = colors i (some (c,(a,y))) →
        b = c ∧ x = y by
      obtain ⟨rfl,rfl⟩ := h i b c a x y hn he
      rfl
    decide +kernel
  · intro b c x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert b c x y
    decide +kernel

theorem frame_proof : Frame Prod.fst (rows colors) :=
  certify_proof check_proof

end ParticleLoss.SixFrame
