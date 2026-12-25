/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FramePieces.Assembly
public import ParticleLoss.SixFrame.Statements
public import ParticleLoss.HananiGlue.Statements
import Mathlib.Tactic

/-! # Allowing six-point blocks in the induction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FramePieces
open Finset Starter KirkmanGlue GroupDesign HananiFrame
variable {X Y G K I : Type}
theorem small_proof [Fintype X] (h : Fintype.card X = 4 ∨ Fintype.card X = 5 ∨ Fintype.card X = 6) :
    Small X := by
  rcases h with e | e | e
  · exact rename (X := Fin 4) (Fintype.equivOfCardEq (by simp [e]))
      (HananiFrame.make ⟨_,SmallGroups.fourBlock,SmallGroups.four⟩)
  · exact rename (X := Fin 5) (Fintype.equivOfCardEq (by simp [e]))
      (HananiFrame.make SmallGroups.five_tile)
  · exact rename (X := Fin 6) (Fintype.equivOfCardEq (by simp [e])) ⟨_,SixFrame.frame⟩

theorem from_block (B : Finset X) (hs : Small ↥B) :
    ∃ D, Piece (Prod.fst : X × Fin 3 → X) (fun y => y.1 ∈ B) D := by
  obtain ⟨D,hd⟩ := hs
  let e := (Function.Embedding.subtype (· ∈ B)).prodMap (Function.Embedding.refl (Fin 3))
  refine ⟨_,place_proof e ?_ ?_ hd⟩
  · rintro ⟨x,i⟩
    constructor
    · exact fun h => ⟨(⟨x,h⟩,i),rfl⟩
    · rintro ⟨⟨⟨y,hy⟩,k⟩,he⟩
      change (y,k) = (x,i) at he
      exact (congrArg Prod.fst he) ▸ hy
  · intro x y
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem make_proof {g : X → G} {B : I → Finset X} (h : Design g B)
    (hs : ∀ j, Small ↥(B j)) :
    ∃ D, Frame (fun y : X × Fin 3 => g y.1) D := by
  choose D hd using fun j => from_block (B j) (hs j)
  exact ⟨_,assemble_proof h Prod.fst hd⟩

theorem recurse_proof [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (size : ∀ j, (B j).card = 4 ∨ (B j).card = 5 ∨ (B j).card = 6)
    (hs : ∀ a, HananiGlue.H (fiber g a).card) : HananiGlue.H (Fintype.card X) := by
  obtain ⟨F,hf⟩ := make_proof h (fun j => small_proof (by rw [Fintype.card_coe]; exact size j))
  let g' := fun p : X × Fin 3 => g p.1
  have localRows (a : G) : ∃ A, HananiLocal.Aligned (fiber g' a) A := by
    apply HananiLocal.align
    unfold g'
    rw [fiber_triple,show 2*((fiber g a).card*3)+1 = 6*(fiber g a).card+1 by omega]
    exact hs a
  choose A ha using localRows
  have result := HananiLocal.finish (HananiGlue.assemble hf ha)
  rw [Fintype.card_prod,Fintype.card_fin,
    show 2*(Fintype.card X*3)+1 = 6*Fintype.card X+1 by omega] at result
  exact result

end ParticleLoss.FramePieces
