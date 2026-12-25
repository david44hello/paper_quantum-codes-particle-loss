/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiComplete.Model
public import ParticleLoss.OneThirtyThree.Statements
public import ParticleLoss.Thirteen.Statements
import Mathlib.Tactic

/-! # The final almost parallel classes and the exact spectrum -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiComplete
open Finset Families Hanani HananiGlue
variable {q : ℕ}
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem resolution_proof : Resolution (Nineteen.system table) 24 := by
  apply Nineteen.certify table 24 (by decide)
  · decide +kernel
  · intro x y hne
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · intro k hk
    rw [Fintype.existsUnique_iff_card_one]
    revert k
    decide +kernel

theorem sizes_proof : Links.classSize (Nineteen.system table) 24 3 = 8 ∧
    ∀ k, k ≠ 24 → Links.classSize (Nineteen.system table) k 3 = 16 := by
  obtain ⟨hr,ha⟩ := Hanani.sizes resolution_proof
  refine ⟨by omega,?_⟩
  intro k hk
  have := ha k hk
  omega

theorem code_proof : Attains 3 (cubic (Nineteen.system table)) ∧ Optimal 49 3 25 := by
  have hw := (cubic_code (by decide : 1 ≤ 49) resolution_proof.sts resolution_proof.count).1
  exact ⟨hw,optimal_of_attains (by decide) (by decide) hw⟩

theorem existence_proof : ExistenceInput := by
  apply OneThirtyThree.reduction.mpr
  exact ⟨25,Nineteen.system table,24,resolution_proof⟩

/-- The two exclusions apply to almost parallel resolutions only. -/
theorem spectrum_proof (hq : 3 ≤ q) : Present q ↔ q % 6 = 1 ∧ q ≠ 7 ∧ q ≠ 13 := by
  refine ⟨fun h => ?_,fun h => existence_proof q hq h.1 h.2.1 h.2.2⟩
  have hr : q % 6 = 1 := by
    obtain ⟨_,_,_,hd⟩ := h
    have := (Hanani.sizes hd).1
    omega
  exact ⟨hr,fun e => Hanani.seven (e ▸ h),fun e => Thirteen.thirteen (e ▸ h)⟩

theorem realization_proof (hq : 3 ≤ q) (hr : q % 6 = 1) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    HananiCodes.Realized q :=
  HananiCodes.realize (existence_proof q hq hr h7 h13)

theorem three_particles_proof (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  apply TripleCodes.witness hq hr
  exact fun h => Hanani.forget_sizes existence_proof q hq h h7 h13

end ParticleLoss.HananiComplete
