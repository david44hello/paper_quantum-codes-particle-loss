/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SmallGroups.Tables
public import ParticleLoss.GroupDesign.Statements
public import ParticleLoss.Kirkman.Statements
public import ParticleLoss.Directions.Statements
import Mathlib.Tactic

/-! # A recursion using only the group sizes and the transversal blocks -/

@[expose] public section
noncomputable section

namespace ParticleLoss.SmallGroups
open Finset Kirkman GroupDesign
variable {X G I : Type}

theorem base_proof : K 0 ∧ K 1 ∧ K 2 ∧ K 3 := by
  obtain ⟨⟨A,a,fa,_⟩,_⟩ := Directions.ternary_codes (g := 1) (by decide)
  obtain ⟨⟨B,b,fb,_⟩,_⟩ := Directions.ternary_codes (g := 2) (by decide)
  exact ⟨⟨_,A,a,fa⟩,⟨_,B,b,fb⟩,⟨_,_,Kirkman.resolution⟩,⟨_,_,certify twenty_one_proof⟩⟩

theorem five_tile : Tile (Fin 5) :=
  ⟨_,fiveBlock,five_proof⟩

theorem group_card (i : Fin 5) :
    (fiber (Prod.fst : Fin 5 × Fin 3 → Fin 5) i).card = 3 := by
  revert i
  decide +kernel

theorem thirty_three_proof : K 5 := by
  have h := fill five_tile base_proof.2.1 (fun i => by
    rw [group_card]
    exact base_proof.2.1)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem recurse_proof [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (hs : ∀ a, K (fiber g a).card) : K (Fintype.card X) :=
  GroupDesign.step h sizes ⟨_,fourBlock,four_proof⟩ five_tile base_proof.2.1 hs

theorem ninety_three_proof : K 15 := by
  have h := recurse_proof five_proof.1 (fun i => .inl (five_proof.2 i)) (fun i => by
    rw [group_card]
    exact base_proof.2.2.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end ParticleLoss.SmallGroups
