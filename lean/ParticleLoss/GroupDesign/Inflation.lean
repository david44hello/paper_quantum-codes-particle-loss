/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Lift
public import ParticleLoss.GroupDesign.Cap
import Mathlib.Tactic

/-! # From four- and five-point blocks to the Kirkman induction step -/

@[expose] public section
noncomputable section

namespace ParticleLoss.GroupDesign
open Finset Kirkman KirkmanGlue
variable {X Y G I : Type}

theorem fiber_triple [Fintype X] [DecidableEq G] (g : X → G) (a : G) :
    (fiber (fun p : X × Fin 3 => g p.1) a).card = (fiber g a).card * 3 := by
  have eq : fiber (fun p : X × Fin 3 => g p.1) a =
      (fiber g a) ×ˢ (univ : Finset (Fin 3)) := by
    ext p
    simp [fiber]
  rw [eq,card_product,card_univ,Fintype.card_fin]

theorem step_proof [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (four : Tile (Fin 4)) (five : Tile (Fin 5)) (nine : K 1)
    (hs : ∀ a, K (fiber g a).card) : K (Fintype.card X) := by
  have small (i : I) : Tile ↥(B i) := by
    rcases sizes i with he | he
    · exact tile_congr_proof (Fintype.equivOfCardEq (by simp [he])) four
    · exact tile_congr_proof (Fintype.equivOfCardEq (by simp [he])) five
  have blocks := inflate_proof h small
  unfold K at hs ⊢
  have result := fill_proof blocks nine (fun a => by
    rw [fiber_triple,show 2*((fiber g a).card*3+1)+1 = 6*(fiber g a).card+3 by omega]
    exact hs a)
  rw [Fintype.card_prod,Fintype.card_fin,
    show 2*(Fintype.card X*3+1)+1 = 6*Fintype.card X+3 by omega] at result
  exact result

end ParticleLoss.GroupDesign
