/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiDevelopment.Model
public import ParticleLoss.HananiTrim.Model
public import Mathlib.Algebra.Ring.Fin

/-! # Near parallel classes on 31 and 55 points

In each table, the first two rows are the two copies of the cyclic
group in one starting class. Color one also contains infinity.
Color zero denotes the omitted point.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiSeeds
open Finset Hanani HananiGlue HananiDevelopment

def residual (n : ℕ) : Point Bool (Fin (3*n)) → ℕ
  | some (false,x) => x.val % n + 1
  | _ => 0

def first5 (_ : Unit) : Point Bool (Fin (3*5)) → ℕ
  | some (false,x) => ![0,1,2,2,3,2,5,4,6,8,3,4,9,7,5] x
  | some (true,x) => ![1,3,7,4,10,9,9,8,6,5,10,8,10,6,7] x
  | none => 1

def first9 (_ : Unit) : Point Bool (Fin (3*9)) → ℕ
  | some (false,x) => ![0,1,2,2,3,2,4,5,3,6,7,8,4,9,12,3,10,5,15,14,4,11,5,13,16,17,18] x
  | some (true,x) => ![1,6,8,7,17,16,13,14,18,13,6,11,12,9,17,14,11,9,10,10,18,16,8,15,7,15,12] x
  | none => 1

def remaining : Finset ℕ := (HananiTrim.remaining.erase 5).erase 9

end ParticleLoss.HananiSeeds
