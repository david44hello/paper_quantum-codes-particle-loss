/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Model
public import ParticleLoss.KirkmanGlue.Model
public import Mathlib.Data.Finset.Prod

/-! # Almost parallel rows on a subset with one distinguished point -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiLocal
open Finset Families Hanani KirkmanGlue Starter
variable {V W I J X : Type} {q K : ℕ} {D : Blocks q K} {r : Fin K}

def hit (A : System V I) (i : I) (x : V) : Prop :=
  ∃ B, A i B ∧ x ∈ B

/-- The residual label is s. The other allowed rows miss just one point
of P each. Pairs are unique as labelled occurrences, including row s. -/
structure Near (A : System V I) (P : V → Prop) (Q : I → Prop) (s : I) : Prop where
  support : ∀ i B, A i B → Q i ∧ ∀ x ∈ B, P x
  size : ∀ i B, A i B → B.card = 3
  packing : ∀ i B C, A i B → A i C → ∀ x, x ∈ B → x ∈ C → B = C
  pair : ∀ x y, P x → P y → x ≠ y →
    ∃! p : I × Finset V, A p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2
  almost : ∀ i, Q i → i ≠ s → ∃! x, P x ∧ ¬ hit A i x

abbrev Classes (X : Type) := System (Point X) (Option X)

/-- Ordinary labels are exactly the elements of L. The residual row
omits infinity so several copies may share that point. -/
structure Aligned (L : Finset X) (A : Classes X) : Prop
    extends Near A (within L) (· ∈ insertNone L) none where
  free : ¬ hit A none none

end ParticleLoss.HananiLocal
