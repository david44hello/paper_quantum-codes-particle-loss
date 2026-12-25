/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiGlue.Pairs
public import ParticleLoss.HananiLocal.Statements
public import ParticleLoss.HananiFrame.Statements
import Mathlib.Tactic

/-! # A recursion on Hanani systems from group-divisible designs -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiGlue
open Finset Hanani KirkmanGlue Starter GroupDesign HananiFrame HananiLocal
variable {X G I : Type} [Fintype X] [DecidableEq G]
variable {g : X → G} {F : Rows X} {A : G → Classes X}
theorem assemble_proof (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) :
    Near (combine F A) (fun _ => True) (fun _ => True) none := by
  refine ⟨fun _ _ _ => ⟨trivial,fun _ _ => trivial⟩,?_,packing_proof hf ha,
    fun x y _ _ => pairs_proof hf ha x y,?_⟩
  · rintro j B (⟨a,hb⟩ | ⟨i,_,hb⟩)
    · exact (ha a).size j B hb
    · exact hf.size i B hb
  · rintro (_ | i) _ hne
    · exact (hne rfl).elim
    · simpa only [true_and] using omission_proof hf ha i

theorem fill_proof (h : Four g) (hs : ∀ a, Present (2*(fiber g a).card+1)) :
    Present (2*Fintype.card X+1) := by
  obtain ⟨F,hf⟩ := HananiFrame.make h
  choose A ha using fun a => HananiLocal.align (fiber g a) (hs a)
  exact HananiLocal.finish (assemble_proof hf ha)

theorem recurse_proof {B : I → Finset X} (h : Design g B)
    (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (hs : ∀ a, H (fiber g a).card) : H (Fintype.card X) := by
  have small (i : I) : Tile ↥(B i) := by
    rcases sizes i with he | he
    · exact tile_congr (Fintype.equivOfCardEq (by simp [he]))
        (show Tile (Fin 4) from ⟨_,SmallGroups.fourBlock,SmallGroups.four⟩)
    · exact tile_congr (Fintype.equivOfCardEq (by simp [he])) SmallGroups.five_tile
  have result := fill_proof (inflate h small) (fun a => by
    rw [fiber_triple,show 2*((fiber g a).card*3)+1 = 6*(fiber g a).card+1 by omega]
    exact hs a)
  rw [Fintype.card_prod,Fintype.card_fin,
    show 2*(Fintype.card X*3)+1 = 6*Fintype.card X+1 by omega] at result
  exact result

end ParticleLoss.HananiGlue
