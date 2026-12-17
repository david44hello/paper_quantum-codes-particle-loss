/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Inputs
public import ParticleLoss.Families.Statements
import Mathlib.Tactic

/-! # Optimality conditional on published design existence -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

theorem optimal_of_attains (hq : 1 ≤ q) (hN : 2 ≤ N) {P : Supports q K}
    (h : Attains N P) : Optimal q N K := by
  refine ⟨⟨word N P,h.1,h.2.1⟩,?_⟩
  intro J V hv
  have le := Boson.one_loss_bound hq hN hv
  rw [← h.2.2.1] at le
  exact Nat.le_of_mul_le_mul_right le hq

/-- The two-mode endpoint needs no design-existence result. -/
theorem two_mode_optimal : Optimal 2 4 2 := by
  obtain ⟨F,_,h⟩ := two_modes
  exact optimal_of_attains (by decide) (by decide) h

/-- Theorem 6(i), given the Kirkman and Hanani existence results. -/
theorem three_particles (kirkman : KirkmanInput) (hanani : HananiInput)
    (hq : 3 ≤ q) (residue : q % 6 = 1 ∨ q % 6 = 3) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    Optimal q 3 ((q+1)/2) := by
  have design : ∃ m, ∃ D : Blocks q m, Uniform D 3 2 ∧ 2*m = q+1 := by
    rcases residue with r | r
    · exact hanani q hq r h7 h13
    · obtain ⟨m,D,d,fd⟩ := kirkman q hq r
      obtain ⟨u,_,count⟩ := empty_class (by omega) d fd
      exact ⟨m+1,extend D,u,count⟩
  obtain ⟨m,D,d,count⟩ := design
  obtain ⟨att,eq⟩ := cubic_code (by omega) d count
  rw [← eq]
  exact optimal_of_attains (by omega) (by decide) att

/-- Theorem 6(ii), given resolvable ordinary and augmented quadruple systems. -/
theorem four_particles (ordinary : QuadrupleInput) (augmented : AugmentedInput)
    (hq : 2 ≤ q) (even : Even q) (nd : ¬ 3 ∣ q) :
    Optimal q 4 ((q+1)*(q+2)/6) := by
  by_cases two : q = 2
  · subst q
    exact two_mode_optimal
  have design : ∃ m, ∃ D : Blocks q m, Augmented D := by
    by_cases r : q % 12 = 4 ∨ q % 12 = 8
    · obtain ⟨m,D,d,fd⟩ := ordinary q r
      obtain ⟨M,b,fm⟩ := matching_resolution hq even
      exact ⟨_,_,add_matchings d fd b fm⟩
    · obtain ⟨a,ha⟩ := even
      exact augmented q (by omega) (by omega)
  obtain ⟨m,D,d⟩ := design
  obtain ⟨att,eq⟩ := quartic_code hq d
  rw [← eq, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
  exact optimal_of_attains (by omega) (by decide) att

end ParticleLoss.Families
