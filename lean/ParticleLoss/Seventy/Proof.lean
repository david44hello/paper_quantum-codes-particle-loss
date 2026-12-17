/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Seventy.Model
public import ParticleLoss.FirstRange.Statements
import Mathlib.Tactic

/-! # Three groups from the aligned ten-point seed and the extended initial range -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Seventy
open Finset ParticleLoss.Alignment ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.TriplingSeries
variable {v : ℕ}

set_option maxHeartbeats 4000000 in
/-- The concrete ten-point resolution with four closed rows. -/
theorem table : Augmented (Ten.classes color) ∧
    ClosedRows (Ten.classes color) {0,1,2,3} {0,1,2,3} := by
  constructor
  · apply Ten.certify <;> decide +kernel
  · have hc : ∀ i ∈ ({0,1,2,3} : Finset (Fin 21)), ∀ x ∈ ({0,1,2,3} : Finset (Fin 10)),
        Ten.cell color i x ⊆ {0,1,2,3} := by decide +kernel
    intro i hi x hx
    exact ⟨_,⟨x,rfl⟩,(Ten.mem color i x x).mpr rfl,hc i hi x hx⟩

/-- Starting from the aligned ten, both twenty-six and seventy are aligned. -/
theorem seeds : Seed 10 ∧ Seed 26 ∧ Seed 70 := by
  have ha : Seed 10 := ⟨_,_,table.1,_,_,by decide,by decide,table.2⟩
  have hb : Seed 26 := AlignedSeeds.two_point (v := 10) (by decide) ha
  exact ⟨ha,hb,Alternating.four_point (v := 26) (by decide) (by decide) hb⟩

theorem params (hv : 14 ≤ v) (hr : v % 12 = 2) (h : Seed v) (j : ℕ) :
    2*stage v j = (2*v-7)*9^j+7 ∧ 14 ≤ stage v j ∧ stage v j % 12 = 2 ∧ Seed (stage v j) := by
  induction j with
  | zero =>
    have eq : stage v 0 = v := by
      unfold stage
      rw [pow_zero,mul_one]
      omega
    rw [eq,pow_zero,mul_one]
    exact ⟨by omega,hv,hr,h⟩
  | succ j ih =>
    obtain ⟨he,hv',hr',ha⟩ := ih
    have eq : stage v (j+1) = 9*stage v j-28 := by
      change ((2*v-7)*9^(j+1)+7)/2 = _
      rw [pow_succ,← mul_assoc]
      omega
    rw [eq,pow_succ,← mul_assoc (2*v-7)]
    exact ⟨by omega,by omega,by omega,Alternating.step hv' hr' ha⟩

/-- The two-step recurrence from any aligned order in the required residue. -/
theorem alternate {v : ℕ} (hv : 14 ≤ v) (hr : v % 12 = 2) (h : Seed v) (j : ℕ) :
    Seed (stage v j) ∧ Seed (3*stage v j-8) := by
  obtain ⟨_,hl,hp,ha⟩ := params hv hr h j
  exact ⟨ha,Alternating.four_point hl hp ha⟩

/-- The family beginning at twenty-six and seventy, with decoders and doublings. -/
theorem listed {v : ℕ} (h : Listed v) : Family v := by
  obtain ⟨j,hj⟩ := h
  have ha := seeds.2.1
  obtain ⟨_,hl,hp,_⟩ := params (by decide) (by decide) ha j
  obtain ⟨hs,ht⟩ := alternate (by decide) (by decide) ha j
  rcases hj with rfl | rfl
  · exact Alternating.family_of (by omega) ⟨stage 26 j/2,by omega⟩ hs
  · exact Alternating.family_of (by omega) ⟨(3*stage 26 j-8)/2,by omega⟩ ht

/-- Every admissible order below eighty-six. -/
theorem bounded {v : ℕ} (hv : 2 ≤ v) (hu : v < 86) (he : Even v) (hd : ¬ 3 ∣ v) :
    Family v := by
  by_cases h : v < 70
  · exact FirstRange.first_range hv h he hd
  by_cases hr : v % 12 = 2 ∨ v % 12 = 10
  · have cases : v = 70 ∨ v = 74 ∨ v = 82 := by omega
    rcases cases with rfl | rfl | rfl
    · exact listed ⟨0,.inr rfl⟩
    · exact (StemChain.chains 3).2
    · exact with_decoder (v := 82) (by decide) (NineSeries.family 2)
  apply with_decoder hv
  apply FourDesigns.iterate hv he
  obtain ⟨w,rfl⟩ := he
  have hw : 2 ≤ w := by omega
  have even : Even w := even_iff_two_dvd.mpr (by omega)
  have a := FirstRange.initial (FirstRange.first_range hw (by omega) even (by omega))
  exact add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)

/-- The ordinary and both square-free conclusions below 172 in their residues. -/
theorem ordinary {v : ℕ} (hu : v < 172) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := bounded (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

/-- An equivalent restricted form of the augmentation hypothesis. -/
theorem reduction : AugmentedInput ↔ Uncovered := by
  rw [FirstRange.reduction]
  constructor
  · intro h v hv hr hx hp _
    exact h v (by omega) hr hx hp
  intro h v hv hr hx hp
  by_cases hu : v < 86
  · exact FirstRange.initial (bounded (by omega) hu (even_iff_two_dvd.mpr (by omega)) (by omega))
  by_cases hl : Listed v
  · exact FirstRange.initial (listed hl)
  exact h v (by omega) hr hx hp hl

end ParticleLoss.Seventy
