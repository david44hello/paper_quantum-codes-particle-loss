/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CellWord.Proof

/-! # Certifying cell sizes and pair witnesses from the four recorded members -/
@[expose] public section
noncomputable section

namespace ParticleLoss.CellWord
open ParticleLoss.RowWitness

/-- A complete local check at every point forces the permitted cell sizes. -/
theorem sizes {q m : ℕ} (u : Colors q m) (h : ∀ i x, check u i x = true) :
    ∀ i x, (Ten.cell u i x).card = 4 ∨ (Ten.cell u i x).card = 2 := by
  exact sizes_proof u h

/-- The repeated member identifies a two-point cell. -/
theorem pair {q m : ℕ} (u : Colors q m) (h : ∀ i x, check u i x = true)
    (x y : Fin q) (i : Fin m) (hp : pairCheck u x y i = true) :
    PairAt u x y i := by
  exact pair_proof u h x y i hp

end ParticleLoss.CellWord
