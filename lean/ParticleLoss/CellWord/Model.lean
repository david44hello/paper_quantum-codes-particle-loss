/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowWitness.Model

/-! # Four bytes naming the members of a cell -/
@[expose] public section

namespace ParticleLoss.CellWord
open ParticleLoss.RowWitness
variable {q m : ℕ}

/-- Read the low four bytes from right to left, starting at zero. -/
def digit (w k : ℕ) : ℕ := w / 256^k % 256

/-- The named point exists and has exactly the same color. -/
def agrees (f : Fin q → ℕ) (w a : ℕ) : Bool :=
  if h : a < q then f ⟨a,h⟩ == w else false

/-- A pair lists its two members twice. A quadruple lists four distinct members. -/
def check (u : Colors q m) (i : Fin m) (x : Fin q) : Bool :=
  let w := u i x
  let a := digit w 0
  let b := digit w 1
  let c := digit w 2
  let d := digit w 3
  decide (a < b ∧ ((a = c ∧ b = d) ∨ (b < c ∧ c < d))) &&
    decide (x.val = a ∨ x.val = b ∨ x.val = c ∨ x.val = d) &&
    agrees (u i) w a && agrees (u i) w b && agrees (u i) w c && agrees (u i) w d

/-- At a proposed pair row only the full color and the repeat need checking. -/
def pairCheck (u : Colors q m) (x y : Fin q) (i : Fin m) : Bool :=
  u i y == u i x && digit (u i x) 0 == digit (u i x) 2

end ParticleLoss.CellWord
