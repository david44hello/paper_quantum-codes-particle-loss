/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Decade.Model
public import ParticleLoss.Octet.Statements
public import ParticleLoss.ThirteenInputs.Statements
import Mathlib.Tactic

/-! # Checking the thirty-eight point table and recovering the next orders -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Decade
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 48000000 in
/-- The explicit rows have the two allowed cell sizes. -/
theorem sizes : ∀ i x, (Ten.cell color i x).card = 4 ∨ (Ten.cell color i x).card = 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
/-- Every increasing pair occurs in its specified row as a two-point cell. -/
theorem pairs : ∀ x y, x < y → PairAt color x y (pairRow x y) := by
  unfold PairAt
  decide +kernel

set_option maxHeartbeats 18000000 in
/-- Every increasing triple occurs in its specified row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  unfold TripleAt
  decide +kernel

set_option maxHeartbeats 8000000 in
/-- The two concrete resolutions and their point and row injections. -/
theorem nested : Augmented (Ten.classes small) ∧ Augmented (Ten.classes color) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let e := Fin.castLEEmb (show 10 ≤ 38 by decide)
  let f := Fin.castLEEmb (show 21 ≤ 259 by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,?_,e,f,?_⟩
  · apply Ten.certify <;> decide +kernel
  · exact RowWitness.certify color (by decide) ⟨sizes,
      fun x y h => ⟨_,pairs x y h⟩,fun x y z h g => ⟨_,triples x y z h g⟩⟩
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

/-- The embedded ten-point design gives thirty-eight inside ninety-four. -/
theorem extensions : Extension 10 38 ∧ Extension 38 94 ∧ Extension 94 206 := by
  have h : Extension 10 38 := ⟨_,_,_,_,nested.1,nested.2.1,nested.2.2⟩
  have h94 : Extension 38 94 := StemChain.next_order (by decide) (by decide) 1 rfl h
  exact ⟨h,h94,StemChain.next_order (by decide) (by decide) 1 rfl h94⟩

/-- All doublings of the new chain, including witnesses with recovery.
Ordinary and square-free conclusions begin at positive doublings. -/
theorem families (j : ℕ) : Family (28*2^j-18) := by
  exact StemChain.families (s := 10) (by decide) (by decide) 1 extensions.1 j

/-- The unrestricted optima and decoders at all admissible orders below 110. -/
theorem bounded {v : ℕ} (hv : 2 ≤ v) (hu : v < 110) (he : Even v) (hd : ¬ 3 ∣ v) :
    Family v := by
  by_cases h : v < 94
  · exact Octet.bounded hv h he hd
  by_cases hr : v % 12 = 2 ∨ v % 12 = 10
  · have cases : v = 94 ∨ v = 98 ∨ v = 106 := by omega
    rcases cases with rfl|rfl|rfl
    · exact Decade.families 2
    · exact (Alternating.families 1).1
    · exact EightInTwentyTwo.family 3
  obtain ⟨w,rfl⟩ := he
  have hw : 2 ≤ w := by omega
  have even : Even w := even_iff_two_dvd.mpr (by omega)
  have a := FirstRange.initial (Octet.bounded hw (by omega) even (by omega))
  exact with_decoder hv (FourDesigns.iterate hv ⟨w,rfl⟩
    (add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)))

/-- Ordinary and both square-free results for the two residues below 220. -/
theorem ordinary {v : ℕ} (hu : v < 220) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := bounded (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

/-- Just the twelve listed requests and the binary embedding suffice for the full inputs. -/
theorem sufficient (h8 : Extension 8 16) (h : ThirteenInputs.Holds twelve) :
    AugmentedInput ∧ QuadrupleInput := by
  apply ThirteenInputs.sufficient h8
  intro p hp
  have sub : ∀ a ∈ ThirteenInputs.requests, a = (10,38) ∨ a ∈ twelve := by
    decide +kernel
  rcases sub p hp with rfl|hm
  · exact extensions.1
  · exact h p hm

end ParticleLoss.Decade
