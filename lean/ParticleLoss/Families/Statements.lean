/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Cubic
public import ParticleLoss.Families.Quartic
public import ParticleLoss.Families.Matchings
import Mathlib.Tactic

/-! # Finite claims for the perfect three- and four-particle constructions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- The two-mode resolution has one pair and no quadruples. -/
theorem two_modes : ∃ F : Blocks 2 1, Augmented F ∧ Attains 4 (quartic F) := by
  let D : Blocks 2 0 := fun _ _ => False
  have d : Uniform D 4 3 := by
    refine ⟨fun _ _ h => h.elim,fun _ _ _ h => h.elim,?_⟩
    intro A hA
    have size : A.card ≤ 2 := by simpa using card_le_univ A
    omega
  have fd : Full D := fun k => Fin.elim0 k
  obtain ⟨M,m,fm⟩ := matching_resolution (q := 2) le_rfl (by decide)
  have aug := add_matchings d fd m fm
  exact ⟨merge D M, aug, (quartic_code le_rfl aug).1⟩

end ParticleLoss.Families
