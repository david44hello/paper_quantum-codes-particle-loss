/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TripleCodes.Model
public import ParticleLoss.KirkmanOrders.Statements
import Mathlib.Tactic

/-! # The remaining local input for the three-particle theorem -/

@[expose] public section
noncomputable section

namespace ParticleLoss.TripleCodes
open Finset Families Kirkman
variable {q : ℕ}

theorem unrestricted_proof (hq : 3 ≤ q) (hr : q % 6 = 3) :
    Optimal q 3 ((q+1)/2) := by
  obtain ⟨_,_,_,_,_,opt⟩ := KirkmanOrders.codes hq hr
  exact opt

theorem square_free_proof (hq : 3 ≤ q) (hr : q % 6 = 3) :
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D :=
  Affine.kirkman_codes KirkmanOrders.kirkman hq hr

theorem witness_proof (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3) (extra : Required q) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  have partition : ∃ m, ∃ D : Blocks q m, Uniform D 3 2 ∧ 2*m = q+1 := by
    rcases hr with r | r
    · exact extra r
    obtain ⟨m,D,d,fd⟩ := KirkmanOrders.kirkman q hq r
    obtain ⟨u,_,count⟩ := empty_class (by omega) d fd
    exact ⟨m+1,extend D,u,count⟩
  obtain ⟨m,D,d,count⟩ := partition
  obtain ⟨att,eq⟩ := cubic_code (by omega) d count
  rw [← eq]
  exact ⟨D,d,att,optimal_of_attains (by omega) (by decide) att⟩

theorem three_particles_proof (hanani : HananiInput) (hq : 3 ≤ q)
    (hr : q % 6 = 1 ∨ q % 6 = 3) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    Optimal q 3 ((q+1)/2) :=
  Families.three_particles KirkmanOrders.kirkman hanani hq hr h7 h13

end ParticleLoss.TripleCodes
