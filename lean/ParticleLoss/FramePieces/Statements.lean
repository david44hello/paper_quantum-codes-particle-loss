/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FramePieces.Recursion

@[expose] public section
noncomputable section

namespace ParticleLoss.FramePieces
open Finset Starter KirkmanGlue GroupDesign HananiFrame
variable {X Y G K I : Type}

theorem place {g : X → G} {s : Y → K} {P : Y → Prop} {D : Rows X}
    (e : X ↪ Y) (he : ∀ y, P y ↔ y ∈ Set.range e)
    (hs : ∀ x y, s (e x) = s (e y) ↔ g x = g y) (h : Frame g D) :
    Piece s P (push (paired e) e D) := by
  exact place_proof e he hs h

theorem assemble {g : X → G} {B : I → Finset X} (h : Design g B)
    (s : Y → X) {D : I → Rows Y} (hd : ∀ j, Piece s (fun y => s y ∈ B j) (D j)) :
    Frame (fun y => g (s y)) (join D) := by
  exact assemble_proof h s hd

theorem small [Fintype X] (h : Fintype.card X = 4 ∨ Fintype.card X = 5 ∨ Fintype.card X = 6) :
    Small X := by
  exact small_proof h

theorem make {g : X → G} {B : I → Finset X} (h : Design g B)
    (hs : ∀ j, Small ↥(B j)) :
    ∃ D, Frame (fun y : X × Fin 3 => g y.1) D := by
  exact make_proof h hs

theorem recurse [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (size : ∀ j, (B j).card = 4 ∨ (B j).card = 5 ∨ (B j).card = 6)
    (hs : ∀ a, HananiGlue.H (fiber g a).card) : HananiGlue.H (Fintype.card X) := by
  exact recurse_proof h size hs

end ParticleLoss.FramePieces
