/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TripleCodes.Results

@[expose] public section
noncomputable section

namespace ParticleLoss.TripleCodes
open Finset Families Kirkman
variable {q : ℕ}

/-- Theorem 6(i) on the entire Kirkman branch. -/
theorem unrestricted (hq : 3 ≤ q) (hr : q % 6 = 3) :
    Optimal q 3 ((q+1)/2) := by
  exact unrestricted_proof hq hr

/-- Both square-free one-loss optima on the Kirkman branch. -/
theorem square_free (hq : 3 ≤ q) (hr : q % 6 = 3) :
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D := by
  exact square_free_proof hq hr

/-- The same labelled partition supplies the unrestricted decoder
and attains the bound. Only the other branch needs a supplied design. -/
theorem witness (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3) (extra : Required q) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact witness_proof hq hr extra

/-- Theorem 6(i), using only the cited Hanani input of Families.Inputs. -/
theorem three_particles (hanani : HananiInput) (hq : 3 ≤ q)
    (hr : q % 6 = 1 ∨ q % 6 = 3) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    Optimal q 3 ((q+1)/2) := by
  exact three_particles_proof hanani hq hr h7 h13

end ParticleLoss.TripleCodes
