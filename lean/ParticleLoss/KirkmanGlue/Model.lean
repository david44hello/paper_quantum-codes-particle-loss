/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starter.Model
public import Mathlib.Data.Finset.Option

/-! # Resolutions centered on the points of a pairwise balanced design -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

abbrev System (V I : Type) := I → Finset V → Prop

/-- Full resolution on the indicated subsets of points and rows. -/
structure On (D : System V I) (P : V → Prop) (Q : I → Prop) : Prop where
  support : ∀ i B, D i B → Q i ∧ ∀ x ∈ B, P x
  size : ∀ i B, D i B → B.card = 3
  row : ∀ i, Q i → ∀ x, P x → ∃! B, D i B ∧ x ∈ B
  pair : ∀ x y, P x → P y → x ≠ y →
    ∃! p : I × Finset V, D p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2

def push (e : V ↪ W) (f : I ↪ J) (D : System V I) : System W J :=
  fun j C => ∃ i B, D i B ∧ f i = j ∧ B.map e = C

def within (L : Finset X) : Point X → Prop
  | none => True
  | some (_,i) => i ∈ L

def center (i : X) : Finset (Point X) :=
  insertNone (Finset.cons (false,i) {(true,i)} (by simp))

structure Centered (L : Finset X) (D : System (Point X) X) : Prop
    extends On D (within L) (· ∈ L) where
  fixed : ∀ i ∈ L, D i (center i)

def Balanced (L : I → Finset X) : Prop :=
  ∀ x y, x ≠ y → ∃! i, x ∈ L i ∧ y ∈ L i

def unionRows (D : I → System (Point X) X) : System (Point X) X :=
  fun i B => B = center i ∨ ∃ j, D j i B

end ParticleLoss.KirkmanGlue
