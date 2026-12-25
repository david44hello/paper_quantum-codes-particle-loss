/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Dilation.Model
public import ParticleLoss.SquareFree.Model
public import ParticleLoss.Boson.Model

/-! # The two channels on arbitrary input density matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Input
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {q N t K : ℕ} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E}

/-- Amplitudes are determined by their values on the input basis. -/
def LinearSplit (V : Split I A E) : Prop :=
  ∀ v a e, V v a e = ∑ i, V (Pi.single i 1) a e * v i

def keep (V : Split I A E) (e : E) : Matrix A I ℂ :=
  Matrix.of fun a i => V (Pi.single i 1) a e

def lose (V : Split I A E) (a : A) : Matrix E I ℂ :=
  Matrix.of fun e i => V (Pi.single i 1) a e

def info (V : Split I A E) (M : Matrix I I ℂ) : ℝ :=
  entropy (send (keep V) M) - entropy (send (lose V) M)

/-- The normalized code projector in input coordinates. -/
def codeState (W : Fin K → I → ℂ) : Matrix I I ℂ :=
  (K : ℂ)⁻¹ • ∑ k, vecMulVec (W k) (star (W k))

end ParticleLoss.Input
