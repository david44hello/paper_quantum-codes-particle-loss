/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Model
public import ParticleLoss.Boson.Model

/-! # Correcting fewer losses by discarding additional particles -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Successive
open Finset Matrix ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N s t K : ℕ}

variable {I A B E F J S : Type}

/-- B is the survivor sector after the smaller loss E. Splitting B
produces the final survivor A and the additional loss F. Splitting the
combined loss J gives F followed by E, so both orders produce A,F,E. -/
def Regroup [Fintype B] [Fintype J] (small : Split I B E) (large : Split I A J)
    (D : A → Matrix F B ℂ) (L : F → Matrix E J ℂ) : Prop :=
  ∀ v a f e, (∑ b, D a f b * small v b e) = ∑ j, L f e j * large v a j

/-- The channel identity on arbitrary input cross terms. -/
def TraceLaw [Fintype B] [Fintype E] [Fintype F] [Fintype J]
    (small : Split I B E) (large : Split I A J) (D : A → Matrix F B ℂ) : Prop :=
  ∀ v w a c, (∑ f, ∑ e, (∑ b, D a f b * small v b e) *
    conj (∑ b, D c f b * small w b e)) = ∑ j, large v a j * conj (large w c j)

/-- Only the extra loss becomes an additional Kraus index.
Neither original loss register is an argument of the recovery. -/
def prepend [Fintype A] (D : A → Matrix F B ℂ) (R : Recovery K A S) : Recovery K B (S × F) :=
  fun p k b => ∑ a, R p.1 k a * D a p.2 b

end ParticleLoss.Successive
