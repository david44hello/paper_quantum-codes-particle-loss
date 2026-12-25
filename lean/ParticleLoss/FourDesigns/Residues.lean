/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourDesigns.Iterate
import Mathlib.Tactic

/-! # Reducing the general results to the augmented input -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourDesigns
open Finset ParticleLoss.Families
variable {q : ℕ}

theorem augmented_all (ha : AugmentedInput) (hq : 2 ≤ q) (he : Even q) (hd : ¬ 3 ∣ q) :
    Aug q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases two : q = 2
    · subst q
      obtain ⟨D,hD,_⟩ := two_modes
      exact ⟨1,D,hD⟩
    by_cases h : q % 12 = 2 ∨ q % 12 = 10
    · exact ha q (by omega) h
    obtain ⟨v,rfl⟩ := he
    have hv : 2 ≤ v := by omega
    have even : Even v := even_iff_two_dvd.mpr (by omega)
    have d := ih v (by omega) hv even (by omega)
    exact add_pairs hq ⟨v,rfl⟩ (double hv even d)

/-- Recover an ordinary resolution from the augmented input alone. -/
theorem ordinary_of_augmented (ha : AugmentedInput) : QuadrupleInput := by
  intro v hr
  have hh : 2 ≤ v/2 := by omega
  have he : Even (v/2) := even_iff_two_dvd.mpr (by omega)
  have h := double hh he (augmented_all ha hh he (by omega))
  rw [show v/2+v/2=v by omega] at h
  exact h

/-- All even orders prime to three with just the augmented existence input. -/
theorem optimal (ha : AugmentedInput) (hq : 2 ≤ q) (he : Even q) (hd : ¬ 3 ∣ q) :
    Optimal q 4 ((q+1)*(q+2)/6) := by
  exact bosons hq (augmented_all ha hq he hd)

/-- All three sectors at the ordinary residue classes with the same input. -/
theorem all_codes (ha : AugmentedInput) (hr : q % 12 = 4 ∨ q % 12 = 8) :
    AllCodes q := by
  refine ⟨optimal ha (by omega) (even_iff_two_dvd.mpr (by omega)) (by omega),?_⟩
  exact Affine.quadruple_codes (ordinary_of_augmented ha) hr

end ParticleLoss.FourDesigns
