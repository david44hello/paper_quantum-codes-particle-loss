/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Input.Model

/-! # Recovery with input and output in the same particle space -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

def columns (W : Fin K → I → ℂ) : Matrix I (Fin K) ℂ := Matrix.of fun i k => W k i

def insertCode (W : Fin K → I → ℂ) (X : Matrix (Fin K) (Fin K) ℂ) : Matrix I I ℂ :=
  columns W * X * (columns W)ᴴ

def projector (W : Fin K → I → ℂ) : Matrix I I ℂ := columns W * (columns W)ᴴ

def Supported (W : Fin K → I → ℂ) (M : Matrix I I ℂ) : Prop :=
  projector W * M * projector W = M

def IsChannel {S : Type} [Fintype S] (F : S → Matrix I A ℂ) : Prop :=
  ∑ s, (F s)ᴴ * F s = 1

/-- A trace-preserving recovery acts on survivors alone and restores
every density matrix supported on the input code. -/
def Restores (V : Split I A E) (W : Fin K → I → ℂ) : Prop :=
  Orth W ∧ ∃ (S : Type) (_ : Fintype S) (F : S → Matrix I A ℂ), IsChannel F ∧
    ∀ M, Density M → Supported W M → send F (send (keep V) M) = M

end ParticleLoss.Physical
