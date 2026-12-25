/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Hankel

/-! # Annihilation images and the centered symmetric vector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Symmetric
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K M n r p : ℕ}

/-- Physical unnormalized one-loss amplitudes. The index is the
first-mode occupation of the survivors. True removes a first-mode particle. -/
def lossImage (N : ℕ) (x : Word) (b : Bool) (i : ℕ) : ℂ :=
  (Real.sqrt (N:ℝ) : ℂ) * fock (N-1) (slice b x) i

def single (j : ℕ) : Word := fun i => if i = j then (Real.sqrt 3 : ℂ) else 0

/-- The six images of the three six-particle words. -/
def sixTable (k : Fin 3) (b : Bool) : Word :=
  if k = 0 then single (if b then 2 else 3)
  else if k = 1 then
    if b then single 4 else fun i =>
      if i = 5 then (Real.sqrt (3/5) : ℂ) else if i = 0 then (Real.sqrt (12/5) : ℂ) else 0
  else if b then fun i =>
      if i = 5 then -(Real.sqrt (12/5) : ℂ) else if i = 0 then (Real.sqrt (3/5) : ℂ) else 0
    else single 1

/-- One-particle trace on raw symmetric kernels. -/
def reduceOne (A : ℕ → Word) (i j : ℕ) : ℂ := A i j + A (i+1) (j+1)

/-- Reverse and sign the second coordinate to obtain a symmetric tensor. -/
def Signed (N : ℕ) (A : ℕ → Word) (v : Word) : Prop :=
  ∀ i ≤ N, ∀ j ≤ N, v (i+j) = (-1)^j * A i (N-j)

def reduced (M r : ℕ) (v : Word) (i j : ℕ) : ℂ :=
  pair (M-r) (window v i) (window v j)

def Uniform (M r : ℕ) (v : Word) : Prop :=
  ∀ i ≤ r, ∀ j ≤ r, reduced M r v i j = ((r:ℂ)+1)⁻¹ * delta r i j

def UnitState (M : ℕ) (v : Word) : Prop :=
  (∀ i, M < i → v i = 0) ∧ pair M v v = 1

def squareTrace (N : ℕ) (A : ℕ → Word) : ℂ :=
  ∑ i ∈ range (N+1), weight N i * pair N (A i) (A i)

end ParticleLoss.Symmetric
