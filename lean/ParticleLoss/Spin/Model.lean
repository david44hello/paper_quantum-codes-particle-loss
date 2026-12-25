/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Decoder

/-! # Spin in the binomially weighted two-mode coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

/-- The spin basis is ordered by m = N/2 − i. In raw coordinates the
raising and lowering coefficients are integers. The occupation basis
uses the square-root binomial factors in TwoMode.fock. -/
def raising (N : ℕ) (x : Word) : Word := fun i => ((N:ℂ)-i) * x (i+1)
def lowering (x : Word) : Word := fun i => (i:ℂ) * x (i-1)
def axial (N : ℕ) (x : Word) : Word := fun i => ((N:ℂ)/2-i) * x i

def ZeroMean (N : ℕ) (x : Word) : Prop :=
  (pair N (raising N x) x + pair N (lowering x) x)/2 = 0 ∧
  (pair N (raising N x) x - pair N (lowering x) x)/(2*Complex.I) = 0 ∧
  pair N (axial N x) x = 0

def OneBody (N : ℕ) (x : Word) : Gram :=
  fun b d => pair (N-1) (slice b x) (slice d x)

def superpose (C : Encoder K) (v : Fin K → ℂ) : Word := fun i => ∑ k, v k * C k i

def Anticoherent (N : ℕ) (C : Encoder K) : Prop :=
  ∀ v, pair N (superpose C v) (superpose C v) = 1 → ZeroMean N (superpose C v)

def UniformMarginal (N : ℕ) (C : Encoder K) : Prop :=
  ∀ v, pair N (superpose C v) (superpose C v) = 1 → OneBody N (superpose C v) = half

/-- The four spin-9/2 words from Serrano-Ensástiga, Chryssomalakos and Martin,
Phys. Rev. A 111, 022435 (2025), Eq. (D10), in the above order.
After division by the occupation weights and multiplication by √672,
the phased endpoint is √35 + 14i. -/
def rawNine (a b : ℂ) (k : Fin 4) (i : ℕ) : ℂ :=
  if k = 0 then (if i = 3 then a else if i = 7 then -b else 0)
  else if k = 1 then (if i = 2 then -b else if i = 6 then -a else 0)
  else if k = 2 then (if i = 0 then a*b + 14*Complex.I else if i = 4 then 1
    else if i = 8 then a*b else 0)
  else if i = 1 then a*b else if i = 5 then -1
    else if i = 9 then a*b + 14*Complex.I else 0

def codeNine : Encoder 4 := fun k i =>
  TwoMode.scale 672 * rawNine (Real.sqrt 5) (Real.sqrt 7) k i

end ParticleLoss.Spin
