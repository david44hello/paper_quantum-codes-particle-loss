/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Kirkman.Witness

@[expose] public section
noncomputable section

namespace ParticleLoss.Kirkman
open Finset Families
variable {q K : ℕ} {α : Type} [DecidableEq α]

theorem certify {u : Fin K → Fin q → α} (h : Table u) :
    Uniform (classes u) 3 2 ∧ Full (classes u) := by
  exact certify_proof h

theorem resolution : Uniform (classes fifteen) 3 2 ∧ Full (classes fifteen) := by
  exact resolution_proof

/-- A supplied resolution gives optima in all three sectors, with
the extra empty class for the unrestricted three-boson construction. -/
theorem all_codes (hq : 3 ≤ q) {D : Blocks q K} (h : Uniform D 3 2) (hf : Full D) :
    K = (q-1)/2 ∧ Affine.Realized 3 D ∧ Attains 3 (cubic (extend D)) ∧
      Optimal q 3 ((q+1)/2) := by
  exact all_codes_proof hq h hf

/-- The same seven classes give the two square-free optima of seven
and the unrestricted optimum of eight. -/
theorem fifteen_modes : Affine.Realized 3 (classes fifteen) ∧
    Attains 3 (cubic (extend (classes fifteen))) ∧ Optimal 15 3 8 := by
  exact fifteen_modes_proof

end ParticleLoss.Kirkman
