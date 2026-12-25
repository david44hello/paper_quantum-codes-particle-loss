/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Kirkman.Model
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Equiv.Basic

/-! # Developing a partition on two copies of an additive group -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Starter
open Finset Families Kirkman
variable {A α : Type} [AddCommGroup A] [Fintype A] [DecidableEq α]

abbrev Point (A : Type) := Option (Bool × A)

/-- Every point lies in one triple. Each copy contributes a unique
point to the triple through infinity. Ordered differences prescribe
the remaining pairs. -/
structure Valid (f : Point A → α) : Prop where
  size : ∀ p, (univ.filter fun q => f q = f p).card = 3
  infinity : ∀ b, ∃! x, f none = f (some (b,x))
  diff : ∀ b c (d : A), (b ≠ c ∨ d ≠ 0) →
    ∃! x, f (some (b,x)) = f (some (c,x+d))

def shift (k : A) : Point A ≃ Point A :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight k))

def pointIndex (A : Type) [Fintype A] :
    Fin (2 * Fintype.card A + 1) ≃ Point A :=
  Fintype.equivOfCardEq (by simp [Point])

def develop (f : Point A → α) (j : Fin (Fintype.card A))
    (p : Fin (2 * Fintype.card A + 1)) : α :=
  f (shift ((Fintype.equivFin A).symm j) (pointIndex A p))

end ParticleLoss.Starter
