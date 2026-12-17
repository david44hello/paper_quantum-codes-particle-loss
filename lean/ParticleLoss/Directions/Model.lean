/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Parallel classes by translation in two finite affine geometries

At powers of three and two the existence arguments for triples and
quadruples can be given directly. A direction is the block translated
to contain zero. Its translates constitute one class.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Directions
open Finset Families
variable {q b g : ℕ} {G : Type} [AddCommGroup G]

abbrev Space (p g : ℕ) := Fin g → ZMod p

def IsDirection (b : ℕ) (H : Finset G) : Prop :=
  H.card = b ∧ 0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H

abbrev Direction (G : Type) [AddCommGroup G] (b : ℕ) :=
  { H : Finset G // IsDirection b H }

/-- After translating one point of a (b−1)-set to zero, its other
b−2 points must determine a unique direction. -/
def UniqueDirection (G : Type) [AddCommGroup G] (b : ℕ) : Prop :=
  ∀ R : Finset G, R.card = b-2 → 0 ∉ R → ∃! H : Direction G b, R ⊆ H.val

def Parallel (e : Fin q ≃ G) (H : Direction G b) (B : Finset (Fin q)) : Prop :=
  ∃ x : G, ∀ i, i ∈ B ↔ e i - x ∈ H.val

/-- Every direction has a class and every class consists of precisely
its translates. All (b−1)-sets have one labelled parent. -/
def Resolution (e : Fin q ≃ G) (b : ℕ) : Prop :=
  ∃ m, ∃ D : Blocks q m, Uniform D b (b-1) ∧ Full D ∧
    ∃ labels : Fin m ≃ Direction G b, ∀ k B, D k B ↔ Parallel e (labels k) B

end ParticleLoss.Directions
