/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FirstRange.Model
public import ParticleLoss.FortySix.Statements
public import ParticleLoss.Alternating.Statements
public import ParticleLoss.EightInTwentyTwo.Statements
public import ParticleLoss.ThirtyEight.Statements
import Mathlib.Tactic

/-! # Coverage by halving and strict descent through the pair construction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FirstRange
open ParticleLoss.FourDesigns ParticleLoss.Families ParticleLoss.TriplingSeries
variable {v : ℕ}

theorem initial {v : ℕ} (h : Family v) : Aug v := by
  simpa only [pow_zero,mul_one] using (h.1 0).1

/-- Every order in the two exceptional residue classes below seventy. -/
theorem seeds {v : ℕ} (hu : v < 70) (hr : v % 12 = 2 ∨ v % 12 = 10) :
    Aug v := by
  have cases : v = 2 ∨ v = 10 ∨ v = 14 ∨ v = 22 ∨ v = 26 ∨ v = 34 ∨
      v = 38 ∨ v = 46 ∨ v = 50 ∨ v = 58 ∨ v = 62 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact initial (StemChain.chains 0).1
  · exact initial (StemChain.chains 1).1
  · exact initial (StemChain.chains 1).2
  · exact initial (EightInTwentyTwo.family 1)
  · exact initial (StemChain.chains 2).1
  · exact initial (StemChain.chains 2).2
  · exact initial (with_decoder (v := 38) (by decide) ThirtyEight.codes.2.2)
  · exact initial (FortySix.chain 1)
  · exact initial (EightInTwentyTwo.family 2)
  · exact initial (StemChain.chains 3).1
  · exact initial sixty_two

/-- Every admissible order below seventy, with unrestricted optima and
decoders, and ordinary resolutions and square-free results at positive doublings. -/
theorem first_range {v : ℕ} (hv : 2 ≤ v) (hu : v < 70)
    (he : Even v) (hd : ¬ 3 ∣ v) : Family v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    apply with_decoder hv
    apply FourDesigns.iterate hv he
    by_cases hr : v % 12 = 2 ∨ v % 12 = 10
    · exact seeds hu hr
    obtain ⟨w,rfl⟩ := he
    have hw : 2 ≤ w := by omega
    have even : Even w := even_iff_two_dvd.mpr (by omega)
    have a := initial (ih w (by omega) hw (by omega) even (by omega))
    exact add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)

/-- The ordinary residue classes below 140, including all three sector conclusions. -/
theorem ordinary {v : ℕ} (hu : v < 140) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := first_range (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

/-- None of the listed explicit orders requires an existence hypothesis. -/
theorem explicit_family {v : ℕ} (h : Explicit v) : Family v := by
  obtain ⟨j,hj⟩ := h
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · exact with_decoder (NineSeries.lower j) (NineSeries.family j)
  · exact (Alternating.families j).1
  · exact (Alternating.families j).2
  · exact (StemChain.chains j).2
  · exact EightInTwentyTwo.family j

/-- A strict descent to an order congruent to ten modulo twelve. -/
theorem descend {v : ℕ} (h : FromPair v) :
    ∃ k : ℕ, 12*k+10 < v ∧ (Aug (12*k+10) → Family v) := by
  obtain ⟨k,j,hj,rfl⟩ := h
  refine ⟨k,?_,fun ha => StemChain.from_pair k ha j⟩
  have hp : 4 ≤ 2^j := by
    change 2^2 ≤ (2:ℕ)^j
    exact Nat.pow_le_pow_right (by decide) hj
  have ht := Nat.mul_le_mul_left (2+12*k+6) hp
  unfold StemChain.order
  omega

/-- The first five stages of descent as arithmetic progressions. -/
theorem progressions (k : ℕ) :
    FromPair (36*k+26) ∧ FromPair (84*k+58) ∧ FromPair (180*k+122) ∧
    FromPair (372*k+250) ∧ FromPair (756*k+506) := by
  refine ⟨⟨k,2,by decide,?_⟩,⟨k,3,by decide,?_⟩,⟨k,4,by decide,?_⟩,
    ⟨k,5,by decide,?_⟩,⟨k,6,by decide,?_⟩⟩ <;> norm_num [StemChain.order] <;> omega

/-- The full augmented input is equivalent to the restricted remaining orders. -/
theorem reduction : AugmentedInput ↔ Remaining := by
  constructor
  · intro h v hv hr _ _
    exact h v (by omega) hr
  intro h v hv hr
  change Aug v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hu : v < 70
    · exact seeds hu hr
    by_cases hex : Explicit v
    · exact initial (explicit_family hex)
    by_cases hp : FromPair v
    · obtain ⟨k,hk,ha⟩ := descend hp
      exact initial (ha (ih (12*k+10) hk (by omega) (by omega)))
    exact h v (by omega) hr hex hp

end ParticleLoss.FirstRange
