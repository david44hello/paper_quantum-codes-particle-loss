/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CycleColors.Model

/-! # Perfect matchings for all residual edges -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ResidualFactors
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open ParticleLoss.RowPositions
open ParticleLoss.RowDistances
open ParticleLoss.CycleColors
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

abbrev Label (n : ℕ) := Unit ⊕ (Batch n × Fin 3) ⊕ Batch n

def mate (i : Fin 3) : Label n → Position n → Position n
  | .inl _ => fun x => x + pos (diameter n)
  | .inr (.inl (k,c)) => move (evenStep k) (pos (oddStep i k)) c
  | .inr (.inr k) => partner (-pos (oddStep i k))

def Listed (m : Position n → Position n) (e : Place n → Edge n) : Prop :=
  (∀ k, (e k).card ≤ 2) ∧ ∀ x, ∃ k, x ∈ e k ∧ m x ∈ e k

end ParticleLoss.ResidualFactors
