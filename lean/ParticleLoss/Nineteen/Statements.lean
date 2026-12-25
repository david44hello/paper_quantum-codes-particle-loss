/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nineteen.Example

@[expose] public section
noncomputable section

namespace ParticleLoss.Nineteen
open Finset Families Hanani
variable {q K : ℕ}

/-- A table may have several omitted points in the residual row.
Two points both labelled zero never count as a pair. -/
theorem certify (u : Fin K → Fin q → ℕ) (r : Fin K) (count : 2*K = q+1)
    (size : ∀ k x, u k x ≠ 0 → (Kirkman.cell u k x).card = 3)
    (pairs : ∀ x y, x ≠ y → ∃! k, u k x ≠ 0 ∧ u k x = u k y)
    (holes : ∀ k, k ≠ r → ∃! x, u k x = 0) : Resolution (system u) r := by
  exact certify_proof u r count size pairs holes

theorem nineteen : Resolution (system data) 9 ∧ Links.classSize (system data) 9 3 = 3 ∧
    ∀ k, k ≠ 9 → Links.classSize (system data) k 3 = 6 := by
  exact nineteen_proof

/-- The first order in the positive Hanani range. -/
theorem code : Attains 3 (cubic (system data)) ∧ Optimal 19 3 10 := by
  exact code_proof

end ParticleLoss.Nineteen
