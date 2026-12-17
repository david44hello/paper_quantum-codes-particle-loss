/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FirstRange.Model

/-! # An aligned ten-point table and another alternating family -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Seventy
open Finset ParticleLoss.Alignment ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.TriplingSeries
variable {v : ℕ}

/-- Each decimal digit gives a cell, starting at point zero in the units place.
The first four rows close on the first four points. -/
def digits : ℕ → ℕ
  | 0 => 2212210000
  | 1 => 2322321100
  | 2 => 3223221010
  | 3 => 4433220110
  | 4 => 1102200110
  | 5 => 212010110
  | 6 => 1200011210
  | 7 => 102222010
  | 8 => 1221001100
  | 9 => 120211100
  | 10 => 2120101010
  | 11 => 2011021010
  | 12 => 1010120210
  | 13 => 1002112100
  | 14 => 21102110
  | 15 => 1320232210
  | 16 => 3332103210
  | 17 => 4021433210
  | 18 => 3101213210
  | 19 => 222313210
  | 20 => 2413034210
  | _ => 0

def color (i : Fin 21) (x : Fin 10) : ℕ :=
  digits i.val / 10^x.val % 10

/-- Every second order from a starting value v of at least fourteen. -/
def stage (v j : ℕ) := ((2*v-7)*9^j+7)/2

def Listed (v : ℕ) : Prop :=
  ∃ j : ℕ, v = stage 26 j ∨ v = 3*stage 26 j-8

def Uncovered : Prop :=
  ∀ v : ℕ, 86 ≤ v → v % 12 = 2 ∨ v % 12 = 10 →
    ¬ FirstRange.Explicit v → ¬ FirstRange.FromPair v → ¬ Listed v → Aug v

end ParticleLoss.Seventy
