/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySixLinks.Flats
import Mathlib.Tactic

/-! # Three new extensions and seven remaining requests -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySixLinks
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

/-- All three required extensions hold without assumptions. -/
theorem extensions : Extension 10 46 ∧ Extension 14 46 ∧ Extension 16 46 := by
  obtain ⟨h,ht,hs,it,isub⟩ := group_embeddings
  obtain ⟨g,hf,jf⟩ := flat_embedding
  exact ⟨⟨_,_,_,_,ht,h,it⟩,⟨_,_,_,_,hf,g,jf⟩,⟨_,_,_,_,hs,h,isub⟩⟩

/-- The new chain through 110 gives unrestricted witnesses and decoders,
and ordinary and square-free conclusions at positive doublings. -/
theorem families (j : ℕ) : Family (32*2^j-18) := by
  exact StemChain.families (s := 14) (by decide) (by decide) 1 extensions.2.1 j

/-- The unrestricted conclusions hold at every admissible order below 118. -/
theorem bounded {v : ℕ} (hv : 2 ≤ v) (hu : v < 118) (he : Even v) (hd : ¬ 3 ∣ v) :
    Family v := by
  by_cases h : v < 110
  · exact Decade.bounded hv h he hd
  by_cases hr : v = 110
  · subst v
    exact FortySixLinks.families 2
  obtain ⟨w,rfl⟩ := he
  have hw : 2 ≤ w := by omega
  have even : Even w := even_iff_two_dvd.mpr (by omega)
  have a := FirstRange.initial (Decade.bounded hw (by omega) even (by omega))
  exact with_decoder hv (FourDesigns.iterate hv ⟨w,rfl⟩
    (add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)))

/-- The ordinary and square-free conclusions in their residues below 236. -/
theorem ordinary {v : ℕ} (hu : v < 236) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := bounded (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

/-- The seven listed embeddings would imply both design inputs in full. -/
theorem sufficient (h : ThirteenInputs.Holds seven) : AugmentedInput ∧ QuadrupleInput := by
  apply TwoCorners.sufficient
  intro p hp
  have sub : ∀ a ∈ TwoCorners.remaining,
      a = (10,46) ∨ a = (14,46) ∨ a = (16,46) ∨ a ∈ seven := by
    decide +kernel
  rcases sub p hp with rfl|rfl|rfl|hm
  · exact extensions.1
  · exact extensions.2.1
  · exact extensions.2.2
  · exact h p hm

end ParticleLoss.FortySixLinks
