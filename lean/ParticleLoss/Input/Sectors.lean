/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Input.Channel
public import ParticleLoss.Boson.Statements
public import ParticleLoss.SquareFree.Statements
import Mathlib.Tactic

/-! # The three occupation sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Input
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {q N t K : ℕ} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E}

omit [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E] in
theorem linear_of_cut (T : A → Matrix E I ℂ)
    (h : ∀ x a e, V x a e = (T a *ᵥ x) e) : LinearSplit V := by
  intro x a e
  simp only [h, mulVec_single_one, col_apply]
  rfl

theorem boson_linear (q N t : ℕ) : LinearSplit (Boson.splitLoss q N t) :=
  linear_of_cut (Boson.cut q N t (N-t)) fun _ _ _ => rfl

theorem square_free_linear (q N t : ℕ) (fermion : Bool) :
    LinearSplit (Nested.splitLoss q N t fermion) := by
  apply linear_of_cut (SquareFree.cut q N t (N-t) fermion)
  intro v a e
  exact (SquareFree.cut_apply fermion v a e).symm

/-- Concavity for unrestricted bosons. -/
theorem boson (hq : 1 ≤ q) (hh : 2*t ≤ N) :
    ConcaveOn ℝ {M : Matrix (Boson.Occ q N) (Boson.Occ q N) ℂ | Density M}
      (info (Boson.splitLoss q N t)) := by
  exact Input.concave (boson_linear q N t) (Boson.normalized_split (by omega))
    (Boson.further_split hq hh)

/-- Concavity for both fermions and hard-core bosons. -/
theorem square_free (q : ℕ) (hh : 2*t ≤ N) (fermion : Bool) :
    ConcaveOn ℝ {M : Matrix (Nested.Sector q N) (Nested.Sector q N) ℂ | Density M}
      (info (Nested.splitLoss q N t fermion)) := by
  exact Input.concave (square_free_linear q N t fermion)
    (SquareFree.normalized_split (by omega) fermion) (SquareFree.further_split hh fermion)

end ParticleLoss.Input
