/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LocalTen.Model

/-! # Line copies and their mixed completion -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen
variable {V I : Type}

def UniqueLine (L : I → Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃! i, x ∈ L i ∧ y ∈ L i

def OnLine (L : I → Finset V) (S : Finset (Option V)) : Prop :=
  ∃ i, S ⊆ insertNone (L i)

abbrev Extra (I : Type) := I × Fin 12
abbrev Class (V I : Type) := V ⊕ Extra I
abbrev Sheets (V I : Type) := I → Table (Option V) (Label V)
abbrev Completion (V I : Type) := Table (Option V) (Extra I)

structure Fills (L : I → Finset V) (H : Completion V I) : Prop where
  size : ∀ a B, H a B → B.card = 4
  outside : ∀ a B, H a B → Disjoint B (insertNone (L a.1))
  row : ∀ a x, x ∉ insertNone (L a.1) → ∃! B, H a B ∧ x ∈ B
  excludes : ∀ a B, H a B → ∀ S : Finset (Option V), S.card = 3 → S ⊆ B → ¬ OnLine L S
  incidence : ∀ S : Finset (Option V), S.card = 3 → ¬ OnLine L S →
    ∃! p : Extra I × Finset (Option V), H p.1 p.2 ∧ S ⊆ p.2

def includeLabel (i : I) : Label V → Class V I
  | .inl c => .inl c
  | .inr r => .inr (i,r)

/-- Center pairs are also available in dimension zero. -/
def combine (D : Sheets V I) (H : Completion V I) : Table (Option V) (Class V I) :=
  fun a B => (∃ c, a = .inl c ∧ B = insertNone {c}) ∨
    (∃ i j, a = includeLabel i j ∧ D i j B) ∨
    (∃ k, a = .inr k ∧ H k B)

end ParticleLoss.LineGlue
