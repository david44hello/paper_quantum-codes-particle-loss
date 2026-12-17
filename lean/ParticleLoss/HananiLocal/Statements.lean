/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiLocal.Placement

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiLocal
open Finset Families Hanani KirkmanGlue Starter
variable {V W I J X : Type} {q K : ℕ} {D : Blocks q K} {r : Fin K}

theorem finite_iff (D : Blocks q K) (r : Fin K) :
    Resolution D r ↔ Near D (fun _ => True) (fun _ => True) r ∧ 2*K = q+1 := by
  exact finite_iff_proof D r

theorem reserve (h : Resolution D r) : ∃ x, ¬ hit D r x := by
  exact reserve_proof h

theorem move (e : V ↪ W) (f : I ↪ J) {A : System V I} {s : I}
    (h : Near A (fun _ => True) (fun _ => True) s) :
    Near (push e f A) (· ∈ Set.range e) (· ∈ Set.range f) (f s) := by
  exact move_proof e f h

theorem align (L : Finset X) (h : Present (2*L.card+1)) :
    ∃ A, Aligned L A := by
  exact align_proof L h

theorem finish [Fintype X] {A : Classes X}
    (h : Near A (fun _ => True) (fun _ => True) none) :
    Present (2*Fintype.card X+1) := by
  exact finish_proof h

/-- The degenerate group has only infinity and an empty residual row. -/
theorem singleton : Present 1 := by
  exact singleton_proof

end ParticleLoss.HananiLocal
