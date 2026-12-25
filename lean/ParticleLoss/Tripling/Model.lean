/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.StemGlue.Model
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Three equal groups sharing two points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Tripling
open Finset ParticleLoss.Relabel ParticleLoss.StemGlue ParticleLoss.FourDesigns
open ParticleLoss.SortedDesign ParticleLoss.Families
variable {X : Type} [Fintype X] {n : ℕ}

abbrev Group := Fin 3
abbrev Point (X : Type) := Fin 2 ⊕ (Group × X)

def stem (X : Type) : Finset (Point X) := univ.map Function.Embedding.inl

def fiber (i : Group) : X ↪ Group × X :=
  ⟨fun x => (i,x),fun _ _ h => (Prod.mk.inj h).2⟩

def piece (X : Type) [Fintype X] (i : Group) : Finset (Point X) :=
  univ.disjSum (univ.map (fiber i))

def width (n : ℕ) := 12*n+8

abbrev Position (n : ℕ) := Fin (width n)
abbrev Partial (n : ℕ) := Fin (4*n+5) × Fin (6*n+4)
abbrev FullRow (n : ℕ) := Position n × Position n
abbrev Pattern (n : ℕ) := Frame (Point (Position n)) Group (Partial n) (FullRow n)

def FrameAt (n : ℕ) : Prop :=
  ∃ H : Pattern n, Complete (piece (Position n)) H

end ParticleLoss.Tripling
