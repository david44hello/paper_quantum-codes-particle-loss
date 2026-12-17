/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Model
public import ParticleLoss.Boson.Model

@[expose] public section
noncomputable section

namespace ParticleLoss.Polarization
open Finset Nested
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A]

/-- Linearity on the encoded space. -/
def Expands (V : Split I A E) (W : Fin K → I → ℂ) : Prop :=
  ∀ x a e, V (encode W x) a e = ∑ k, x k * V (W k) a e

/-- A basis W represents its span by all linear combinations. Unit norm
is tested on the physical input. No recovery is assumed here. -/
def SameMarginal (V : Split I A E) (W : Fin K → I → ℂ) (G : E → E → ℂ) : Prop :=
  ∀ x, (∑ i, encode W x i * conj (encode W x i)) = 1 →
    ∀ e f, marginal (V (encode W x)) (V (encode W x)) e f = G e f

end ParticleLoss.Polarization
