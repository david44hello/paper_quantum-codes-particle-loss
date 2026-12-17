/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Octet.Model
public import ParticleLoss.RowWitness.Statements
public import ParticleLoss.Seventy.Statements
import ParticleLoss.Thirteen.Second
import Mathlib.Tactic

/-! # Kernel verification on thirty-four points and extension to eighty-six -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Octet
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 24000000 in
/-- The explicit rows have the two allowed cell sizes. -/
theorem sizes : ∀ i x, (Ten.cell color i x).card = 4 ∨ (Ten.cell color i x).card = 2 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
/-- Every increasing pair occurs in its specified row as a two-point cell. -/
theorem pairs : ∀ x y, x < y → PairAt color x y (pairRow x y) := by
  unfold PairAt
  decide +kernel

set_option maxHeartbeats 12000000 in
/-- Every increasing triple occurs in its specified row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  unfold TripleAt
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The two concrete resolutions and their point and row injections. -/
theorem nested : Augmented (Ten.classes small) ∧ Augmented (Ten.classes color) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let e := Fin.castLEEmb (show 8 ≤ 34 by decide)
  let f := Fin.castLEEmb (show 14 ≤ 209 by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,?_,e,f,?_⟩
  · apply Ten.certify <;> decide +kernel
  · exact RowWitness.certify color (by decide) ⟨sizes,
      fun x y h => ⟨_,pairs x y h⟩,fun x y z h g => ⟨_,triples x y z h g⟩⟩
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

/-- The three-group step supplies an embedded thirty-four point resolution at eighty-six. -/
theorem extensions : Extension 8 34 ∧ Extension 34 86 ∧ Extension 86 190 := by
  have h : Extension 8 34 := ⟨_,_,_,_,nested.1,nested.2.1,nested.2.2⟩
  have h86 : Extension 34 86 := StemChain.next_order (by decide) (by decide) 1 rfl h
  exact ⟨h,h86,StemChain.next_order (by decide) (by decide) 1 rfl h86⟩

/-- Unrestricted witnesses and decoders throughout the chain and all doublings.
Ordinary resolutions and square-free conclusions start at positive doublings. -/
theorem families (j : ℕ) : Family (26*2^j-18) := by
  exact StemChain.families (s := 8) (by decide) (by decide) 1 extensions.1 j

/-- All admissible even orders below ninety-four. -/
theorem bounded {v : ℕ} (hv : 2 ≤ v) (hu : v < 94) (he : Even v) (hd : ¬ 3 ∣ v) :
    Family v := by
  by_cases h : v < 86
  · exact Seventy.bounded hv h he hd
  by_cases h86 : v = 86
  · subst v
    exact Octet.families 2
  obtain ⟨w,rfl⟩ := he
  have hw : 2 ≤ w := by omega
  have even : Even w := even_iff_two_dvd.mpr (by omega)
  have a := FirstRange.initial (Seventy.bounded hw (by omega) even (by omega))
  exact with_decoder hv (FourDesigns.iterate hv ⟨w,rfl⟩
    (add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)))

/-- Ordinary and both square-free conclusions for the two residues below 188. -/
theorem ordinary {v : ℕ} (hu : v < 188) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := bounded (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

end ParticleLoss.Octet
