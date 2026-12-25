/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiSeeds.Model

/-! # A cyclic near parallel class for 43 points -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FortyThree
open Finset Hanani HananiGlue HananiDevelopment

/-- Group coordinates start at zero. The omitted point has color zero.
Infinity belongs to color one. -/
def first7 (_ : Unit) : Point Bool (Fin (3*7)) → ℕ
  | some (false,x) => ![0,2,2,1,3,2,3,4,5,7,13,6,12,11,5,3,6,8,9,10,4] x
  | some (true,x) => ![1,4,6,5,8,14,9,14,12,7,9,13,10,14,13,12,8,10,11,11,7] x
  | none => 1

def remaining : Finset ℕ := HananiSeeds.remaining.erase 7

end ParticleLoss.FortyThree
