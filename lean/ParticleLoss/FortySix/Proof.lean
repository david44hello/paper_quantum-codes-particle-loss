/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySix.Sizes
public import ParticleLoss.FortySix.Pairs
public import ParticleLoss.FortySix.Triples
public import ParticleLoss.OrbitCert.Statements
public import ParticleLoss.StemChain.Statements
import Mathlib.Tactic

/-! # The kernel certificate and a chain from an embedded pair -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySix
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries
variable {p : ℕ}

/-- A certificate on two copies of the residues modulo 23. -/
theorem certified : ∃ digits : ℕ → ℕ, Certified (color digits) := by
  refine ⟨digits,?_,sizes,?_,?_⟩
  · unfold Fits
    decide +kernel
  · exact fun x y ne => ⟨pairAt x y,pairs x y ne⟩
  · exact fun i y z hy hz ne => ⟨tripleAt i y z,triples i y z hy hz ne⟩

/-- An augmented resolution of 375 rows, including the actual quartic decoder
and the sharp dimension with the extra word. -/
theorem codes : (∃ D : Blocks 46 375, Augmented D ∧ Attains 4 (quartic D)) ∧
    Optimal 46 4 376 ∧ Series 46 := by
  obtain ⟨ds,h⟩ := certified
  have a : Series 46 := OrbitCert.family _ h
  obtain ⟨k,D,hd⟩ := (a 0).1
  change Augmented (q := 46) (K := k) D at hd
  obtain ⟨hw,hc⟩ := quartic_code (by decide : 2 ≤ 46) hd
  have eq : k = 375 := by omega
  subst k
  exact ⟨⟨D,hd,hw⟩,(a 0).2.1,a⟩

/-- The construction with an embedded pair now applies to 46 points. -/
theorem chain (j : ℕ) : Family (44*2^j-42) := by
  obtain ⟨D,hd,_⟩ := codes.1
  exact StemChain.from_pair 3 ⟨375,D,hd⟩ j

/-- The next two unrestricted optima along the chain. -/
theorem examples : Optimal 134 4 3060 ∧ Optimal 310 4 16172 := by
  exact ⟨((chain 2).1 0).2.1,((chain 3).1 0).2.1⟩

end ParticleLoss.FortySix
