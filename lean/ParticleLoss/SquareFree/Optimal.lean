/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Split
public import ParticleLoss.Bound.Statements
public import ParticleLoss.Nested.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem square_free_bound_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    (h : Corrects (splitLoss q N t fermion) W) :
    K * q.choose t ≤ q.choose (N-t) := by
  have hv := normalized_split_proof (q := q) (by omega : t ≤ N) fermion
  have hf := further_split_proof (q := q) hh fermion
  simpa only [sector_card] using code_bound hv hf h

theorem optimal_design_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Corrects (splitLoss q N t fermion) (word D ω) ∧
    ∀ L, ∀ W : Fin L → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W → L ≤ K := by
  obtain ⟨hc,he⟩ := nested_code D hω fermion
  refine ⟨hc,?_⟩
  intro L W hW
  have h := square_free_bound_proof D.modes D.loss D.half fermion hW
  rw [← he] at h
  exact Nat.le_of_mul_le_mul_right h (dimension D).2.1

end ParticleLoss.SquareFree
