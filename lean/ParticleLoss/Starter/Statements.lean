/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starter.Development

@[expose] public section
noncomputable section

namespace ParticleLoss.Starter
open Finset Families Kirkman
variable {A α : Type} [AddCommGroup A] [Fintype A] [DecidableEq α]

theorem translate {f : Point A → α} (h : Valid f) (p q : Point A) (ne : p ≠ q) :
    ∃! k : A, f (shift k p) = f (shift k q) := by
  exact translate_proof h p q ne

theorem table {f : Point A → α} (h : Valid f) : Table (develop f) := by
  exact table_proof h

/-- A single starter suffices for all three optimal one-loss codes
at the corresponding odd order. -/
theorem codes {f : Point A → α} (h : Valid f) :
    let q := 2 * Fintype.card A + 1
    let D := classes (develop f)
    Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 (Fintype.card A + 1) := by
  exact codes_proof h

end ParticleLoss.Starter
