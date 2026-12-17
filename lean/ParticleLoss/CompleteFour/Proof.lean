/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CompleteFour.Model
public import ParticleLoss.LargerParents.Statements
public import ParticleLoss.Comparison.Statements
public import ParticleLoss.FourRates.Statements
public import ParticleLoss.FortySixLinks.Statements
public import ParticleLoss.MatchedFifty.Statements
public import ParticleLoss.FiftyEightLink.Statements
public import ParticleLoss.FirstSixtyTwo.Statements
public import ParticleLoss.NextSixtyTwo.Statements
public import ParticleLoss.SeventyLink.Statements
public import ParticleLoss.EightyTwoLink.Statements
public import ParticleLoss.NinetyFourLink.Statements
import Mathlib.Tactic

/-! # The eleven embeddings close the finite induction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.CompleteFour
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

/-- Every embedding used in the finite induction has a verified witness. -/
theorem inputs : ThirteenInputs.Holds LargerParents.requests := by
  intro p hp
  simp only [LargerParents.requests, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FortySixLinks.extensions.1
  · exact FortySixLinks.extensions.2.1
  · exact FortySixLinks.extensions.2.2
  · exact MatchedFifty.extensions.1
  · exact MatchedFifty.extensions.2.1
  · exact FiftyEightLink.extension
  · exact FirstSixtyTwo.extension
  · exact NextSixtyTwo.extension
  · exact SeventyLink.extension
  · exact EightyTwoLink.extension
  · exact NinetyFourLink.extension

/-- The complete augmented resolution assertion. -/
theorem augmented : AugmentedInput := by
  exact (LargerParents.sufficient inputs).1

/-- The complete ordinary resolution assertion. -/
theorem ordinary : QuadrupleInput := by
  exact (LargerParents.sufficient inputs).2

/-- Every admissible even order and its doublings have witnesses with decoders. -/
theorem families {q : ℕ} (hq : 2 ≤ q) (he : Even q) (hd : ¬ 3 ∣ q) : Family q := by
  exact with_decoder hq (FourDesigns.iterate hq he (FourDesigns.augmented_all augmented hq he hd))

/-- The unrestricted four-particle optimum at every admissible even order. -/
theorem optimal {q : ℕ} (hq : 2 ≤ q) (he : Even q) (hd : ¬ 3 ∣ q) :
    Optimal q 4 ((q+1)*(q+2)/6) := by
  exact FourDesigns.optimal augmented hq he hd

/-- All three sectors at the two ordinary residue classes. -/
theorem all_codes {q : ℕ} (hr : q % 12 = 4 ∨ q % 12 = 8) : AllCodes q := by
  exact FourDesigns.all_codes augmented hr

/-- The extra residue class is outside the progression and has a realizing design. -/
theorem extra_residue {q : ℕ} (h : q % 12 = 8) :
    ¬ Nat.ModEq (Progression.modulus 4) q 4 ∧
      ∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D := by
  refine ⟨?_, (CompleteFour.all_codes (.inr h)).2⟩
  rw [Comparison.outside.1]
  unfold Nat.ModEq
  rw [h]
  decide

/-- The exact square-free optima at ordinary orders and the uniform rate estimate. -/
theorem all_orders :
    (∀ q, q % 12 = 4 ∨ q % 12 = 8 → ThreeRates.ExactAt q 4 1 (q.choose 3 / q)) ∧
    ∀ q, 4 ≤ q → FourRates.Estimate q := by
  exact FourRates.all_orders ordinary

end ParticleLoss.CompleteFour
