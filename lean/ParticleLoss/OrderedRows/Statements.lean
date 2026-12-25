/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OrderedRows.Proof

/-! # The bounded tests certify the original ordered witnesses -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OrderedRows
open ParticleLoss.RowWitness
variable {q m : ℕ}

/-- The gap enumeration checks precisely the strict successors of x. -/
theorem allAfter_iff (x : Fin q) (p : Fin q → Bool) :
    allAfter x p = true ↔ ∀ y, x < y → p y = true := by
  exact allAfter_iff_proof x p

/-- One first-point check gives pair witnesses at their specified rows. -/
theorem pairs (u : Colors q m) (row : Fin q → Fin q → Fin m)
    (hc : ∀ i x, CellWord.check u i x = true)
    (x : Fin q) (h : pairTest u row x = true) :
    ∀ y, x < y → PairAt u x y (row x y) := by
  exact pairs_proof u row hc x h

/-- A triple check is equivalent to the original claim for a fixed first point. -/
theorem triples (u : Colors q m) (row : Fin q → Fin q → Fin q → Fin m)
    (x : Fin q) :
    tripleTest u row x = true ↔
      ∀ y z, x < y → y < z → TripleAt u x y z (row x y z) := by
  exact triples_proof u row x

/-- The first-coordinate checks may be proved in separate ranges. -/
theorem tested (u : Colors q m) (pairRow : Fin q → Fin q → Fin m)
    (tripleRow : Fin q → Fin q → Fin q → Fin m)
    (hc : ∀ i x, CellWord.check u i x = true)
    (hp : ∀ x, pairTest u pairRow x = true)
    (ht : ∀ x, tripleTest u tripleRow x = true) : Tested u := by
  exact tested_proof u pairRow tripleRow hc hp ht

end ParticleLoss.OrderedRows
