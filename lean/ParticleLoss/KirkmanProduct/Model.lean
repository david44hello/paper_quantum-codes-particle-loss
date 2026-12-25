/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Kirkman.Model
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! # Product of resolutions into parallel classes of triples -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

/-- On each cell number the three points without repetitions. -/
def Separates (u : Fin K → Fin m → α) (s : Fin K → Fin m → Fin 3) : Prop :=
  ∀ k x y, u k x = u k y → s k x = s k y → x = y

abbrev Row (K L n : ℕ) := Fin L ⊕ (Fin K × ZMod n)

variable [NeZero n]

def grid (m n : ℕ) [NeZero n] : Fin (m*n) ≃ Fin m × ZMod n :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

def rows (K L n : ℕ) [NeZero n] : Fin (L+K*n) ≃ Row K L n :=
  Fintype.equivOfCardEq (by simp [Row,ZMod.card])

def index (n : ℕ) [NeZero n] : ZMod n ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

/-- The first kind of row repeats the inner resolution on all fibers.
For an outer triple the three shifts are 0, r and 2r, in the order
fixed by s independently of r. -/
def label (u : Fin K → Fin m → α) (v : Fin L → Fin n → β) (s : Fin K → Fin m → Fin 3) :
    Row K L n → Fin m × ZMod n → ((Fin m × β) ⊕ (α × ZMod n))
  | .inl j, (x,y) => .inl (x,v j (index n y))
  | .inr (k,r), (x,y) => .inr (u k x, y - ((s k x).val : ZMod n) * r)

def product (u : Fin K → Fin m → α) (v : Fin L → Fin n → β) (s : Fin K → Fin m → Fin 3)
    (j : Fin (L+K*n)) (x : Fin (m*n)) := label u v s (rows K L n j) (grid m n x)

end ParticleLoss.KirkmanProduct
