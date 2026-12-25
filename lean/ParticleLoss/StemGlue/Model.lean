/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LocalTen.Model

/-! # A common pair and the partial rows of a resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.StemGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen ParticleLoss.FourDesigns
variable {V I R J : Type} {v : ℕ}

structure Shared (S : Finset V) (L : I → Finset V) : Prop where
  two : S.card = 2
  common : ∀ i, S ⊆ L i
  unique : ∀ x ∉ S, ∃! i, x ∈ L i

structure Centered (S X : Finset V) (D : Table V (Option R)) : Prop
    extends Restricted D X (fun _ => True) where
  center : D none S

def Inside (L : I → Finset V) (A : Finset V) : Prop := ∃ i, A ⊆ L i

abbrev Rows (I R J : Type) := (I × R) ⊕ J
abbrev Pieces (V I R : Type) := I → Table V (Option R)
abbrev Frame (V I R J : Type) := Table V (Rows I R J)

def hole (L : I → Finset V) : Rows I R J → Finset V
  | .inl (i,_) => L i
  | .inr _ => ∅

def Across (L : I → Finset V) (H : Frame V I R J) (b t : ℕ) : Prop :=
  ∀ A : Finset V, A.card = t →
    ((∀ a B, H a B → B.card = b → A ⊆ B → ¬ Inside L A) ∧
    (¬ Inside L A → ∃! p : Rows I R J × Finset V, H p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2))

structure Complete (L : I → Finset V) (H : Frame V I R J) : Prop where
  size : ∀ a B, H a B → B.card = 4 ∨ B.card = 2
  support : ∀ a B, H a B → Disjoint B (hole L a)
  row : ∀ a x, x ∉ hole L a → ∃! B, H a B ∧ x ∈ B
  quads : Across L H 4 3
  pairs : Across L H 2 2

def join (D : Pieces V I R) (H : Frame V I R J) :
    Table V (Option (Rows I R J))
  | none, B => ∃ i, D i none B
  | some (.inl (i,r)), B => D i (some r) B ∨ H (.inl (i,r)) B
  | some (.inr j), B => H (.inr j) B

end ParticleLoss.StemGlue
