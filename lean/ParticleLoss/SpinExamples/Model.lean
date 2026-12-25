/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Model
public import Mathlib.LinearAlgebra.Span.Defs

/-! # Coordinates for the two-mode examples

The index i counts particles in the first mode. Okada labels a state by
the difference of its two occupations. For the spin comparison the axial
weight is half the opposite difference, as in the definition of Spin.axial.
-/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinExamples
open ParticleLoss.TwoMode

/-- Entries in the orthonormal occupation basis. -/
def amplitudes (N : ℕ) (x : Word) : Fin (N+1) → ℂ := fun i => fock N x i.val

/-- Chuang, Leung and Yamamoto, equation (3.1), in the preprint. -/
def four (k : Fin 2) (i : Fin 5) : ℂ :=
  if k = 0 then
    if i = 4 ∨ i = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 0
  else if i = 2 then 1 else 0

/-- Okada, section 2.4.2 at k = 6. The argument is the integral weight. -/
def okada (k : Fin 2) (w : ℤ) : ℂ :=
  if k = 0 then
    if w = -4 then (Real.sqrt (6/10) : ℂ)
    else if w = 6 then -(Real.sqrt (4/10) : ℂ) else 0
  else
    if w = -6 then (Real.sqrt (4/10) : ℂ)
    else if w = 4 then (Real.sqrt (6/10) : ℂ) else 0

/-- Serrano-Ensástiga, Chryssomalakos and Martin, equation (D7).
The argument is the magnetic quantum number. -/
def spinThree (k : Fin 3) (m : ℤ) : ℂ :=
  if k = 0 then
    if m = 3 then (Real.sqrt (2/5) : ℂ)
    else if m = -2 then (Real.sqrt (3/5) : ℂ) else 0
  else if k = 1 then
    if m = 2 then -(Real.sqrt (3/5) : ℂ)
    else if m = -3 then (Real.sqrt (2/5) : ℂ) else 0
  else if m = 0 then 1 else 0

def okadaWord (k : Fin 2) (i : Fin 7) : ℂ := okada k (2*(i.val : ℤ)-6)

def spinWord (k : Fin 3) (i : Fin 7) : ℂ := spinThree k (3-(i.val : ℤ))

end ParticleLoss.SpinExamples
