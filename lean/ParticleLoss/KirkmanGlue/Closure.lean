/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Union
import Mathlib.Tactic

/-! # Closure under pairwise balanced designs -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

theorem closure_proof [Fintype X] {L : I → Finset X} (h : Balanced L)
    (hs : ∀ i, ExistsAt (2*(L i).card+1)) :
    ExistsAt (2*Fintype.card X+1) := by
  choose D hd using fun i => center_rows_proof (L i) (hs i)
  have combined := paste_proof h hd
  have final := rename (pointIndex X).symm (Fintype.equivFin X) combined
  exact ⟨_,_,(finite_iff_proof _).mp final⟩

end ParticleLoss.KirkmanGlue
