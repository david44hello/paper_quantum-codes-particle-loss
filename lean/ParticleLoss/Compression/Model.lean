/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Model
public import ParticleLoss.Equality.Model

/-! # Scalar compression of the one-body generators -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Compression
open Finset ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ} {I A E : Type}

def Scalar (P : Fin K → Fin K → ℂ) : Prop :=
  ∃ z : ℂ, ∀ k l, P k l = if k = l then z else 0

/-- Matrix elements of a_i† a_j on the given basis. The bra is k.
The normalized one-loss amplitudes are multiplied by √N. -/
def product [Fintype A] (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ) (i j : E)
    (k l : Fin K) : ℂ :=
  ∑ a, conj ((Real.sqrt (N:ℝ) : ℂ) * V (W k) a i) * ((Real.sqrt (N:ℝ) : ℂ) * V (W l) a j)

/-- The action of an arbitrary one-body matrix is extended to all N
particles and compressed to the code. -/
def compression [Fintype A] [Fintype E] (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ)
    (H : E → E → ℂ) (k l : Fin K) : ℂ :=
  ∑ i, ∑ j, H i j * product N V W i j k l

/-- The complex traceless matrices span the one-body generators. -/
def Generators [Fintype A] [Fintype E] (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ) : Prop :=
  ∀ H : E → E → ℂ, (∑ i, H i i) = 0 → Scalar (compression N V W H)

end ParticleLoss.Compression
