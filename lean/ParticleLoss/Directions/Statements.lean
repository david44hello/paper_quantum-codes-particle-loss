/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Directions.Codes

@[expose] public section
noncomputable section

namespace ParticleLoss.Directions
open Finset Families
variable {q b g : ℕ} {G : Type} [AddCommGroup G]

theorem ternary (g : ℕ) : UniqueDirection (Space 3 g) 3 := by
  exact ternary_proof g

theorem binary (g : ℕ) : UniqueDirection (Space 2 g) 4 := by
  exact binary_proof g

theorem translate (e : Fin q ≃ G) (hb : 2 ≤ b) (h : UniqueDirection G b) :
    Resolution e b := by
  exact translate_proof e hb h

/-- A resolvable triple system and the square-free and bosonic optima
at every positive power of three. No general existence premise. -/
theorem ternary_codes (hg : 1 ≤ g) :
    let q := 3^g
    (∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact ternary_codes_proof hg

/-- A resolvable quadruple system with both square-free optima and
the unrestricted optimum after adjoining the matching and constant words. -/
theorem binary_codes (hg : 2 ≤ g) :
    let q := 2^g
    (∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D) ∧
      Optimal q 4 ((q+1)*(q+2)/6) := by
  exact binary_codes_proof hg

end ParticleLoss.Directions
