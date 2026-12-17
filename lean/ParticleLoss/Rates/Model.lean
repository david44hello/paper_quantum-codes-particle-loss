/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Progression.Model
public import ParticleLoss.Boson.Model

@[expose] public section
noncomputable section

namespace ParticleLoss.Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

/-- The same upper and lower estimates apply to all three choices. -/
inductive Kind where
  | fermion
  | hardCore
  | boson

def realizable (q N t : ℕ) (kind : Kind) (K : ℕ) : Prop :=
  match kind with
  | .fermion => ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W
  | .hardCore => ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t false) W
  | .boson => ∃ W : Fin K → Boson.Occ q N → ℂ, Corrects (Boson.splitLoss q N t) W

def optimum (q N t : ℕ) (kind : Kind) (K : ℕ) : Prop :=
  realizable q N t kind K ∧ ∀ J, realizable q N t kind J → J ≤ K

def dim (q m : ℕ) : Kind → ℕ
  | .fermion | .hardCore => q.choose m
  | .boson => (q+m-1).choose m

def shift (N : ℕ) : ℕ := modulus N + N

def leading (q N t : ℕ) : ℝ :=
  (t.factorial : ℝ) / (N-t).factorial * (q : ℝ)^(N-2*t)

/-- Explicit constant independent of the mode count and sector. -/
def errorConstant (N t : ℕ) : ℝ :=
  ((N-2*t : ℕ) : ℝ) * shift N * 2^(N-2*t)

end ParticleLoss.Rates
