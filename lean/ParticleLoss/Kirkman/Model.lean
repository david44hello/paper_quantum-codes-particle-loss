/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model
public import Mathlib.Data.Fin.VecNotation

/-! # Resolvable triple systems from rows of labels -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Kirkman
open Finset Families
variable {q K : ℕ} {α : Type} [DecidableEq α]

/-- A row partitions the modes by equality of its entries. -/
def cell (u : Fin K → Fin q → α) (k : Fin K) (x : Fin q) : Finset (Fin q) :=
  univ.filter fun y => u k y = u k x

def classes (u : Fin K → Fin q → α) : Blocks q K :=
  fun k B => ∃ x, B = cell u k x

structure Table (u : Fin K → Fin q → α) : Prop where
  size : ∀ k x, (cell u k x).card = 3
  pairs : ∀ x y, x ≠ y → ∃! k, u k x = u k y

def ExistsAt (q : ℕ) : Prop := ∃ K, ∃ D : Blocks q K, Uniform D 3 2 ∧ Full D

/-- Translate the two copies of the residues modulo seven by k.
The point 14 stays in the row's class zero. -/
def fifteen (k : Fin 7) (x : Fin 15) : ℕ :=
  let a : Fin 7 := ⟨(x.val + 7 - k.val) % 7, Nat.mod_lt _ (by decide)⟩
  if x.val < 7 then ![0,1,1,2,1,4,3] a
  else if x.val < 14 then ![0,2,3,3,4,2,4] a
  else 0

end ParticleLoss.Kirkman
