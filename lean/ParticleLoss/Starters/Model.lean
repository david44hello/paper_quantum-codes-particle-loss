/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod

/-! # Six normalized quadruples in the field of order 81 -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Starters
open Finset

abbrev Three := ZMod 3
abbrev Nine := QuadraticAlgebra Three 2 0

def p : Nine := ⟨1,1⟩
def m : Nine := ⟨1,2⟩
def imag : Nine := ⟨0,1⟩

abbrev Plane := QuadraticAlgebra Nine p 0

scoped instance prime : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩

scoped instance first : Fact (∀ r : Three, r ^ 2 ≠ 2 + 0 * r) :=
  ⟨by decide +kernel⟩

scoped instance nineFinite : Fintype Nine :=
  Fintype.ofEquiv (Three × Three) (QuadraticAlgebra.equivProd 2 0).symm

scoped instance planeFinite : Fintype Plane :=
  Fintype.ofEquiv (Nine × Nine) (QuadraticAlgebra.equivProd p 0).symm

scoped instance second : Fact (∀ r : Nine, r ^ 2 ≠ p + 0 * r) :=
  ⟨by decide +kernel⟩

/-- In coordinates u+vw with i²=−1 and w²=1+i, select two points
from each four-set. Their negatives complete the set. -/
def roots (k : Fin 6) : Plane × Plane :=
  match k.val with
  | 0 => (⟨p,p⟩,⟨-imag,p⟩)
  | 1 => (⟨-imag,imag⟩,⟨imag,imag⟩)
  | 2 => (⟨-imag,1⟩,⟨-m,1⟩)
  | 3 => (⟨imag,m⟩,⟨-imag,m⟩)
  | 4 => (⟨-1,1⟩,⟨1,-m⟩)
  | _ => (⟨-1,p⟩,⟨0,-imag⟩)

def mark (k : Fin 6) : Finset Plane := {(roots k).1,(roots k).2}
def shape (k : Fin 6) : Finset Plane :=
  {(roots k).1,(roots k).2,-(roots k).1,-(roots k).2}

def embed (a : Three) : Plane := ⟨⟨a,0⟩,0⟩
def outside : Finset Plane := univ.filter fun z => z.im ≠ 0

abbrev Hit := Fin 6 × Three × Plane
abbrev Sample := Fin 6 × Plane × Plane × Plane

def points : Finset Hit :=
  univ.biUnion fun k : Fin 6 => ({k} ×ˢ (univ ×ˢ shape k))

def samples : Finset Sample :=
  univ.biUnion fun k : Fin 6 => ({k} ×ˢ (mark k ×ˢ (shape k ×ˢ shape k))).filter
    fun t => t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

def point (t : Hit) := embed t.2.1 + t.2.2
def ratio (t : Sample) := (t.2.2.2 - t.2.1) / (t.2.2.1 - t.2.1)

end ParticleLoss.Starters
