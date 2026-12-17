/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Closure

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

theorem embed (e : V ↪ W) (f : I ↪ J) {D : System V I}
    (h : On D (fun _ => True) (fun _ => True)) :
    On (push e f D) (· ∈ Set.range e) (· ∈ Set.range f) := by
  exact embed_proof e f h

theorem finite_iff (D : Blocks m k) :
    On D (fun _ => True) (fun _ => True) ↔ Uniform D 3 2 ∧ Full D := by
  exact finite_iff_proof D

/-- Label the rows by the pairs obtained after removing infinity. -/
theorem center_rows (L : Finset X) (h : ExistsAt (2*L.card+1)) :
    ∃ D, Centered L D := by
  exact center_rows_proof L h

/-- Common center triples appear only once in the union. -/
theorem paste {L : I → Finset X} (h : Balanced L) {D : I → System (Point X) X}
    (hs : ∀ i, Centered (L i) (D i)) :
    On (unionRows D) (fun _ => True) (fun _ => True) := by
  exact paste_proof h hs

/-- Closure of the half orders of Kirkman systems under pairwise balanced designs. -/
theorem closure [Fintype X] {L : I → Finset X} (h : Balanced L)
    (hs : ∀ i, ExistsAt (2*(L i).card+1)) :
    ExistsAt (2*Fintype.card X+1) := by
  exact closure_proof h hs

end ParticleLoss.KirkmanGlue
