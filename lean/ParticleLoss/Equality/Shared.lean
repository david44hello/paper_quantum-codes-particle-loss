/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Statements
public import ParticleLoss.Equality.Model
import Mathlib.Tactic

/-! # The one-particle occupation basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

theorem mode_bijective (q : ℕ) : Function.Bijective (mode (q := q)) :=
  (Sym.oneEquiv (α := Fin q)).bijective

theorem mode_value (i : Fin q) : (mode i).toMultiset = {i} := rfl

end ParticleLoss.Equality
