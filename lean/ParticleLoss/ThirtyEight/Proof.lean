/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThirtyEight.Sizes
public import ParticleLoss.ThirtyEight.Pairs
public import ParticleLoss.ThirtyEight.Triples
public import ParticleLoss.OrbitCert.Statements
import Mathlib.Tactic

/-! # A kernel-verified design and its optimal code -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirtyEight
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
variable {p : ℕ}

/-- A certificate on two copies of the residues modulo 19. -/
theorem certified : ∃ digits : ℕ → ℕ, Certified (color digits) := by
  refine ⟨digits,?_,sizes,?_,?_⟩
  · unfold Fits
    decide +kernel
  · exact fun x y ne => ⟨pairAt x y,pairs x y ne⟩
  · exact fun i y z hy hz ne => ⟨tripleAt i y z,triples i y z hy hz ne⟩

/-- An augmented resolution of 259 rows, including the actual quartic decoder
and the sharp dimension with the extra word. -/
theorem codes : (∃ D : Blocks 38 259, Augmented D ∧ Attains 4 (quartic D)) ∧
    Optimal 38 4 260 ∧ Series 38 := by
  obtain ⟨ds,h⟩ := certified
  have a : Series 38 := OrbitCert.family _ h
  obtain ⟨k,D,hd⟩ := (a 0).1
  change Augmented (q := 38) (K := k) D at hd
  obtain ⟨hw,hc⟩ := quartic_code (by decide : 2 ≤ 38) hd
  have eq : k = 259 := by omega
  subst k
  exact ⟨⟨D,hd,hw⟩,(a 0).2.1,a⟩

end ParticleLoss.ThirtyEight
