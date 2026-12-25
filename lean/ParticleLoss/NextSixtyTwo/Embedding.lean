/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NextSixtyTwo.Incidence
import Mathlib.Tactic

/-! # The first 50 rows contain a resolution of order 16 -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NextSixtyTwo
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

/-- Reuse the listed rows at the inner order. The checks below verify every index anew. -/
def innerPair (x y : Fin 16) : Fin 50 :=
  ⟨(pairRow (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)).val % 50,
    Nat.mod_lt _ (by decide)⟩

def innerTriple (x y z : Fin 16) : Fin 50 :=
  ⟨(tripleRow (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)
    (Fin.castLE (by decide) z)).val % 50, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 20000000 in
theorem innerCells : ∀ i x, CellWord.check small i x = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem innerPairs : ∀ x, OrderedRows.pairTest small innerPair x = true := by
  decide +kernel

set_option maxHeartbeats 22000000 in
theorem innerTriples : ∀ x, OrderedRows.tripleTest small innerTriple x = true := by
  decide +kernel

/-- The initial rows support the entire smaller system. -/
theorem innerResolution : Augmented (Ten.classes small) := by
  exact RowWitness.certify small (by decide)
    (OrderedRows.tested small innerPair innerTriple innerCells innerPairs innerTriples)

/-- The first 50 rows retain the whole cells of the 16-point resolution. -/
theorem nested : Augmented (Ten.classes small) ∧ Augmented (Ten.classes color) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  exact ⟨innerResolution,RowWitness.certify color (by decide)
      (OrderedRows.tested color pairRow tripleRow checked pairChecks tripleChecks),
    MatchedFifty.prefix_cells (by decide) (by decide) small color innerCells checked
      (fun _ _ => rfl)⟩

/-- The concrete resolutions exhibit the extension. -/
theorem extension : Extension 16 62 := by
  exact ⟨_,_,_,_,nested.1,nested.2.1,nested.2.2⟩

end ParticleLoss.NextSixtyTwo
