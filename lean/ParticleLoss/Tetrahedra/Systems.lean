/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tetrahedra.Extension
public import ParticleLoss.SmallGroups.Statements
import Mathlib.Tactic

/-! # Kirkman resolutions on fifty-seven, sixty-nine and one hundred sixty-five points -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Tetrahedra
open Finset Kirkman GroupDesign

theorem card_v : Fintype.card V = 27 := by simp [V]
theorem card_extended : Fintype.card Extended = 33 := by simp [Extended,card_v]

theorem capped_proof : K 9 ∧ K 11 := by
  have nine := SmallGroups.base.2.1
  have fifteen := SmallGroups.base.2.2.1
  constructor
  · have h : Four group := ⟨_,block,translations_proof⟩
    have result := fill h nine (fun a => by rw [group_sizes_proof.1]; exact nine)
    rw [card_v] at result
    exact result
  · have h : Four extendedGroup := ⟨_,extendedBlock,extension_proof⟩
    have result := fill h nine (fun a => by
      cases a
      · rw [group_sizes_proof.2.1]
        exact fifteen
      · rw [group_sizes_proof.2.2]
        exact nine)
    rw [card_extended] at result
    exact result

theorem tripled_proof : K 27 := by
  have result := SmallGroups.recurse translations_proof.1
    (fun i => .inl (translations_proof.2 i)) (fun a => by
      rw [group_sizes_proof.1]
      exact SmallGroups.base.2.2.2)
  rw [card_v] at result
  exact result

end ParticleLoss.Tetrahedra
