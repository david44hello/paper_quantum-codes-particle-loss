/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model

/-! # An augmented quadruple resolution on ten points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ten
open Finset ParticleLoss.Families
variable {q K : ℕ}

def cell (u : Fin K → Fin q → ℕ) (k : Fin K) (x : Fin q) : Finset (Fin q) :=
  univ.filter fun y => u k y = u k x

def classes (u : Fin K → Fin q → ℕ) : Blocks q K :=
  fun k B => ∃ x, B = cell u k x

/-- The first nine classes use the two circles around each affine
point and the pair of its center with infinity. The last twelve use
a line with infinity and three transverse pairs. -/
def color (k : Fin 21) (x : Fin 10) : ℕ :=
  if k.val < 9 then
    if x.val = 9 then 0 else
      (if x.val / 3 = k.val / 3 then 0 else 1) +
      (if x.val % 3 = k.val % 3 then 0 else 1)
  else if h : x.val < 9 then
    let i : Fin 4 := ⟨(k.val-9)/3,by omega⟩
    let t : Fin 4 := ⟨(i.val+2*(i.val%2)+1)%4,by omega⟩
    let y : Fin 9 := ⟨x.val,h⟩
    if (Affine.ternary i y).val = (k.val-9)%3 then 0 else (Affine.ternary t y).val+1
  else 0

end ParticleLoss.Ten
