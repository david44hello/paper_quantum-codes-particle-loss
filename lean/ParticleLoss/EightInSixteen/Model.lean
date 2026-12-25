/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SevenOrders.Model
public import ParticleLoss.SortedDesign.Model

/-! # Two parallel eight-point spaces inside the binary four-space

A row partitions the points by equal labels. The two halves share a
coordinate system on the low three bits. Within one half, a pair of
direction d is determined by two bits. Joining the pairs in the two
halves via each of the four translations accounts for the mixed triples.
-/
@[expose] public section
noncomputable section

namespace ParticleLoss.EightInSixteen
open ParticleLoss.Subsystem ParticleLoss.SortedDesign ParticleLoss.Families

/-- The dot product of two three-bit vectors over the binary field. -/
def parity (mask x : ℕ) : ℕ :=
  let y := mask &&& x
  (y + y/2 + y/4) % 2

/-- For 1 ≤ d ≤ 7, take the smaller endpoint and omit the leading bit of d. -/
def edge (d x : ℕ) : ℕ :=
  let m := if d < 2 then 1 else if d < 4 then 2 else 4
  let y := min x (x ^^^ d)
  y % m + m * (y / (2*m))

/-- Seven rows of parallel planes in each half, seven internal matchings,
twenty-eight rows of mixed planes, and eight matchings between halves. -/
def color (i : Fin 50) (point : Fin 16) : ℕ :=
  let x := point.val % 8
  let side := point.val / 8
  if i.val < 7 then 2*side + parity (i.val+1) x
  else if i.val < 14 then 4*side + edge (i.val-6) x
  else if i.val < 42 then
    let j := i.val-14
    edge (j/4+1) x ^^^ (side * (j%4))
  else x ^^^ (side * (i.val-42))

/-- Restrict the first fourteen rows to the first half. -/
def small (i : Fin 14) (x : Fin 8) : ℕ :=
  color (Fin.castLE (by decide) i) (Fin.castLE (by decide) x)

end ParticleLoss.EightInSixteen
