/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThreeRates.Model
public import ParticleLoss.KirkmanOrders.Statements
public import ParticleLoss.Rates.Statements
import Mathlib.Tactic

/-! # Using the closest lower Kirkman order -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThreeRates
open Finset Nested Progression Rates
open scoped ComplexConjugate
variable {q u N t K : ℕ}
theorem exact_design_proof (D : Design q N t K) : ExactAt q N t K := by
  let ω : Sector q N → ℂ := fun _ => 1
  have hω : Phases D ω := by intro B _; simp [ω]
  obtain ⟨hk,htq,hkq⟩ := dimension D
  refine ⟨hk,htq,hkq,?_,word D ω,(nested_code D hω true).1,?_⟩
  · intro fermion
    obtain ⟨hw,hu⟩ := SquareFree.optimal_design D hω fermion
    exact ⟨⟨word D ω,hw⟩,hu⟩
  · exact superposition_marginal D hω true

theorem bounds_proof (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (D : Design u N t K) (kind : Kind) :
    ∃ J, optimum q N t kind J ∧ K ≤ J ∧ J * dim q t kind ≤ dim q (N-t) kind := by
  classical
  obtain ⟨hk,_,_,hmax,_⟩ := exact_design_proof D
  have hl := realize_all ht hh huq hk hmax kind
  have he : 0 < dim q t kind := by
    cases kind <;> apply Nat.choose_pos <;> omega
  have hb (J : ℕ) (hJ : realizable q N t kind J) : J ≤ dim q (N-t) kind :=
    (Nat.le_mul_of_pos_right J he).trans (Rates.bound ht hh (hu.trans huq) kind hJ)
  let f := realizable q N t kind
  let J := Nat.findGreatest f (dim q (N-t) kind)
  have hJ : f J := Nat.findGreatest_spec (hb K hl) hl
  have htop (L : ℕ) (hL : f L) : L ≤ J := Nat.le_findGreatest (hb L hL) hL
  exact ⟨J,⟨hJ,htop⟩,htop _ hl,Rates.bound ht hh (hu.trans huq) kind hJ⟩

theorem kirkman (hq : 3 ≤ q) (hm : Nat.ModEq (modulus 3) q 3) :
    Nonempty (Design q 3 1 ((q-1)/2)) := by
  rw [show modulus 3 = 6 by decide +kernel] at hm
  have hr : q % 6 = 3 := hm
  obtain ⟨_,_,_,⟨D,_⟩,_⟩ := KirkmanOrders.codes hq hr
  exact ⟨D⟩

theorem progression_proof (hq : 3 ≤ q) (hm : Nat.ModEq (modulus 3) q 3) :
    ExactAt q 3 1 ((q-1)/2) := by
  obtain ⟨D⟩ := kirkman hq hm
  exact exact_design_proof D

theorem upper (hq : 3 ≤ q) (kind : Kind)
    (h : K * dim q 1 kind ≤ dim q 2 kind) : 2*K ≤ q+1 := by
  have hq' : 0 < q := by omega
  apply Nat.le_of_mul_le_mul_right _ hq'
  rw [mul_assoc]
  have hf : 2*q.choose 2 = (q-1)*q := by
    simpa [Nat.factorial,Nat.descFactorial] using
      (falling_ratio (N := 3) (t := 1) q (by decide)).symm
  have hb : 2*(q+1).choose 2 = (q+1)*q := by
    simpa [Nat.factorial,Nat.ascFactorial,add_assoc] using
      (rising_ratio (N := 3) (t := 1) q (by decide)).symm
  have hle : (q-1)*q ≤ (q+1)*q := Nat.mul_le_mul_right _ (by omega)
  cases kind <;> simp only [dim,Nat.choose_one_right,Nat.add_sub_cancel,
    show q+2-1 = q+1 by omega] at h <;> omega

theorem envelope_proof (hq : 3 ≤ q) (kind : Kind) :
    ∃ J, optimum q 3 1 kind J ∧ 0 < J ∧ q ≤ 2*J+6 ∧ 2*J ≤ q+1 := by
  obtain ⟨_,u,hu,huq,gap,hm⟩ := nearby 3 q hq
  obtain ⟨D⟩ := kirkman hu hm
  obtain ⟨J,hJ,lo,hi⟩ := bounds_proof (by decide) (by decide) hu huq D kind
  rw [show modulus 3 = 6 by decide +kernel] at gap hm
  change u % 6 = 3 at hm
  exact ⟨J,hJ,by omega,by omega,upper hq kind hi⟩

theorem all_integers_proof (hq : 3 ≤ q) (kind : Kind) :
    ∃ J, optimum q 3 1 kind J ∧ 0 < J ∧ 0 < leading q 3 1 ∧
      |(J : ℝ) / leading q 3 1 - 1| ≤ 6 / (q : ℝ) := by
  obtain ⟨J,hJ,hp,lo,hi⟩ := envelope_proof hq kind
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlo : (q : ℝ) ≤ 2*J+6 := by exact_mod_cast lo
  have hhi : 2*(J : ℝ) ≤ q+1 := by exact_mod_cast hi
  have he : leading q 3 1 = (q : ℝ)/2 := by
    norm_num [leading,Nat.factorial]
    ring
  rw [he]
  refine ⟨J,hJ,hp,by positivity,?_⟩
  rw [show (J : ℝ) / (q / 2) - 1 = (2*J-q)/q by field_simp,
    abs_div,abs_of_pos hq',div_le_div_iff₀ hq' hq']
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hq'.le

end ParticleLoss.ThreeRates
