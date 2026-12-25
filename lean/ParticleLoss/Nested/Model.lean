/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Channel
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod

/-! # Nested designs and the square-free loss channel -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

abbrev Sector (q m : ℕ) := { B : Finset (Fin q) // B.card = m }

/-- A block not in the design is uncoloured. A block in it carries
exactly one logical label. No count or decoding law is assumed. -/
structure Design (q N t K : ℕ) where
  modes : N ≤ q
  loss : 1 ≤ t
  half : 2*t ≤ N
  color : Sector q N → Option (Fin K)
  local_unique : ∀ (k : Fin K) (T : Sector q t),
    ∃! B : Sector q N, color B = some k ∧ T.val ⊆ B.val
  global_unique : ∀ Y : Sector q (N-t),
    ∃! p : Fin K × Sector q N, color p.2 = some p.1 ∧ Y.val ⊆ p.2.val

def blocks (D : Design q N t K) : Finset (Sector q N) :=
  univ.filter fun B => D.color B ≠ none

def classBlocks (D : Design q N t K) (k : Fin K) : Finset (Sector q N) :=
  univ.filter fun B => D.color B = some k

def parent (D : Design q N t K) (k : Fin K) (T : Sector q t) : Sector q N :=
  (D.local_unique k T).choose

def survivor (D : Design q N t K) (k : Fin K) (T : Sector q t) : Sector q (N-t) :=
  ⟨(parent D k T).val \ T.val, by
    have h : T.val ⊆ (parent D k T).val := (D.local_unique k T).choose_spec.1.2
    rw [card_sdiff_of_subset h, (parent D k T).property, T.property]⟩

def owner (D : Design q N t K) (Y : Sector q (N-t)) : Fin K × Sector q N :=
  (D.global_unique Y).choose

def lookup (D : Design q N t K) (Y : Sector q (N-t)) : Fin K × Sector q t :=
  ((owner D Y).1, ⟨(owner D Y).2.val \ Y.val, by
    have h : Y.val ⊆ (owner D Y).2.val := (D.global_unique Y).choose_spec.1.2
    rw [card_sdiff_of_subset h, (owner D Y).2.property, Y.property,
      Nat.sub_sub_self (by have := D.half; omega)]⟩)

/-- The order is survivors first, followed by the lost modes, each
in increasing order. Each crossing contributes a fermion sign. -/
def sign (fermion : Bool) (Y : Sector q (N-t)) (T : Sector q t) : ℂ :=
  if fermion then (-1 : ℂ) ^ ((Y.val ×ˢ T.val).filter fun p => p.2 < p.1).card else 1

/-- A union of size N represents a disjoint split, and in that case is
the only possible input occupation. This map is independent of the design. -/
def splitLoss (q N t : ℕ) (fermion : Bool) :
    Split (Sector q N) (Sector q (N-t)) (Sector q t) := fun v Y T =>
  if h : (Y.val ∪ T.val).card = N then
    v ⟨Y.val ∪ T.val, h⟩ * sign (N := N) fermion Y T * scale (N.choose t)
  else 0

def Phases (D : Design q N t K) (ω : Sector q N → ℂ) : Prop :=
  ∀ B ∈ blocks D, ω B * conj (ω B) = 1

def word (D : Design q N t K) (ω : Sector q N → ℂ) (k : Fin K) (B : Sector q N) : ℂ :=
  if D.color B = some k then ω B * scale (classBlocks D k).card else 0

def eta (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool)
    (k : Fin K) (T : Sector q t) : ℂ :=
  ω (parent D k T) * sign (N := N) fermion (survivor D k T) T

/-- The syndrome is the first index of the recovery, and the logical
output is the second. Regarded as a single matrix this is the decoder U. -/
def decoder (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool) :
    Recovery K (Sector q (N-t)) (Sector q t) := fun T k Y =>
  if Y = survivor D k T then conj (eta D ω fermion k T) else 0

end ParticleLoss.Nested
