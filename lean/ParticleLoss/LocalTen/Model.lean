/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Relabel.Model
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # A resolution on a subset of the point set -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LocalTen
open Finset ParticleLoss.Relabel
variable {V W I J : Type}

def push (e : V ↪ W) (f : I ↪ J) (D : Table V I) : Table W J :=
  fun j C => ∃ i B, D i B ∧ f i = j ∧ B.map e = C

def OnceIn (D : Table W J) (X : Finset W) (b t : ℕ) : Prop :=
  ∀ S : Finset W, S.card = t → S ⊆ X →
    ∃! p : J × Finset W, D p.1 p.2 ∧ p.2.card = b ∧ S ⊆ p.2

structure Restricted (D : Table W J) (X : Finset W) (Y : J → Prop) : Prop where
  support : ∀ i B, D i B → Y i ∧ B ⊆ X
  size : ∀ i B, D i B → B.card = 4 ∨ B.card = 2
  row : ∀ i, Y i → ∀ x ∈ X, ∃! B, D i B ∧ x ∈ B
  quads : OnceIn D X 4 3
  pairs : OnceIn D X 2 2

abbrev Label (V : Type) := V ⊕ Fin 12

def present (L : Finset V) : Label V → Prop
  | .inl c => c ∈ L
  | .inr _ => True

structure Sheet (L : Finset V) (D : Table (Option V) (Label V)) : Prop
    extends Restricted D (insertNone L) (present L) where
  center : ∀ c ∈ L, D (.inl c) (insertNone {c})

end ParticleLoss.LocalTen
