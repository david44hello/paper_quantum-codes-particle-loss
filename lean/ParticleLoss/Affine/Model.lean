/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Inputs
public import ParticleLoss.Nested.Model

/-! # Affine planes and lines in the occupation labelling -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

def Linked (D : Blocks q K) (E : Design q N 1 K) : Prop :=
  ∀ k B, E.color B = some k ↔ D k B.val

def Both (E : Design q N 1 K) : Prop :=
  ∀ fermion, Corrects (Nested.splitLoss q N 1 fermion) (Nested.word E (fun _ => 1)) ∧
    ∀ J, ∀ W : Fin J → Sector q N → ℂ, Corrects (Nested.splitLoss q N 1 fermion) W → J ≤ K

/-- The same blocks and labels support both square-free codes. -/
def Realized (N : ℕ) (D : Blocks q K) : Prop :=
  ∃ E : Design q N 1 K, Linked D E ∧ Both E

def level {r : ℕ} (u : Fin K → Fin q → Fin r) (k : Fin K) (a : Fin r) : Finset (Fin q) :=
  univ.filter fun x => u k x = a

def fibers {r : ℕ} (u : Fin K → Fin q → Fin r) : Blocks q K :=
  fun k B => ∃ a, B = level u k a

/-- Binary dot product with nonzero mask k+1. The points are labelled
000 through 111, starting at zero. -/
def binary (k : Fin 7) (x : Fin 8) : Fin 2 :=
  let a := k.val+1
  ⟨((a%2)*(x.val%2) + (a/2%2)*(x.val/2%2) + (a/4)*(x.val/4)) % 2,
    Nat.mod_lt _ (by decide)⟩

/-- In row-major order the four maps specify the rows, columns, lines
of slope +1 and lines of slope −1 of the nine-point affine plane. -/
def ternary (k : Fin 4) (x : Fin 9) : Fin 3 :=
  let c := x.val%3
  let r := x.val/3
  ⟨(if k = 0 then r else if k = 1 then c else if k = 2 then r+2*c else r+c) % 3,
    Nat.mod_lt _ (by decide)⟩

def planes := fibers binary
def lines := fibers ternary

/-- All displayed mode numbers are reduced by one in Fin 9. -/
def erased : Sector 9 1 := ⟨{1},by decide⟩
def horizontal : Sector 9 2 := ⟨{0,2},by decide⟩
def vertical : Sector 9 2 := ⟨{4,7},by decide⟩

end ParticleLoss.Affine
