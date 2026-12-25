/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Exterior
import Mathlib.Tactic

/-! # The physical symmetric and alternating representations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SectorAction
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open ParticleLoss.Nested ParticleLoss.Power
open scoped ComplexConjugate ComplexOrder
variable {q n N t : ℕ} {X : Modes q}

/-- The symmetric power action represents all unitary mode changes. -/
theorem symmetric_laws (hx : Xᴴ * X = 1) (n : ℕ) (Y : Modes q) :
    (sym X n)ᴴ * sym X n = 1 ∧ sym (Y * X) n = sym Y n * sym X n := by
  have h : Raw.Isometry (symmetric (q := q) (N := n)) n := Raw.boson_isometry_proof
  exact sector_laws _ h (restriction _ (sym_coords q n) h (symmetric_stable X n)) hx Y

/-- The exterior power action represents all unitary mode changes. -/
theorem exterior_laws (hx : Xᴴ * X = 1) (n : ℕ) (Y : Modes q) :
    (extPower X n)ᴴ * extPower X n = 1 ∧
      extPower (Y * X) n = extPower Y n * extPower X n := by
  have h : Raw.Isometry (squareFree (q := q) (N := n) true) n := Raw.square_isometry_proof true
  exact sector_laws _ h (restriction _ (sq_coords true q n) h (exterior_stable X n)) hx Y

/-- Covariance criterion for the symmetric split. -/
theorem boson (hx : Xᴴ * X = 1) (ht : t ≤ N) :
    Respects (Boson.splitLoss q N t) (sym X N) (sym X (N-t)) (sym X t) := by
  refine Power.respects (n := N) (m := N-t) (t := t) _ _ _ _ ?_
    (sym_coords q N) (sym_coords q (N-t)) (sym_coords q t)
    Raw.boson_isometry_proof Raw.boson_isometry_proof Raw.boson_isometry_proof
    hx (symmetric_stable X N) (symmetric_stable X (N-t)) (symmetric_stable X t)
  exact ⟨Nat.sub_add_cancel ht, fun v Y Z =>
    symmetric_group ht v _ _ List.length_ofFn List.length_ofFn⟩

/-- Covariance criterion for the exterior split. -/
theorem fermion (hx : Xᴴ * X = 1) (ht : t ≤ N) :
    Respects (splitLoss q N t true) (extPower X N) (extPower X (N-t)) (extPower X t) := by
  refine Power.respects (n := N) (m := N-t) (t := t) _ _ _ _ ?_
    (sq_coords true q N) (sq_coords true q (N-t)) (sq_coords true q t)
    (Raw.square_isometry_proof true) (Raw.square_isometry_proof true) (Raw.square_isometry_proof true)
    hx (exterior_stable X N) (exterior_stable X (N-t)) (exterior_stable X t)
  exact ⟨Nat.sub_add_cancel ht, fun v Y Z =>
    square_group ht true v _ _ List.length_ofFn List.length_ofFn⟩

end ParticleLoss.SectorAction
