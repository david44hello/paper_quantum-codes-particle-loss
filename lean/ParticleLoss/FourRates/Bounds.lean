/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourRates.Model
public import ParticleLoss.ThreeRates.Statements
public import ParticleLoss.TriplingSeries.Statements
import Mathlib.Tactic

/-! # Sharp sector ratios from an ordinary resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourRates
open Finset Nested Progression Rates FourDesigns ThreeRates
variable {q u K : ℕ}
theorem witness (hq : 4 ≤ q) (hd : Ordinary q) :
    Nonempty (Design q 4 1 (q.choose 3 / q)) := by
  obtain ⟨k,D,hs,hf⟩ := hd
  obtain ⟨⟨E,_⟩,hk⟩ := Affine.realization (N := 4) hq (by decide) hs hf
  change k*q = q.choose 3 at hk
  rw [← hk,Nat.mul_div_cancel _ (by omega : 0 < q)]
  exact ⟨E⟩

theorem ordinary_proof (hq : 4 ≤ q) (hd : Ordinary q) :
    ExactAt q 4 1 (q.choose 3 / q) := by
  obtain ⟨D⟩ := witness hq hd
  exact ThreeRates.exact_design D

theorem falling (q : ℕ) : 6*q.choose 3 = (q-1)*(q-2)*q := by
  have h := (falling_ratio (N := 4) (t := 1) q (by decide)).symm
  norm_num [Nat.factorial,Nat.descFactorial,Nat.sub_sub] at h
  rw [h]
  ring

theorem rising (q : ℕ) : 6*(q+2).choose 3 = (q+1)*(q+2)*q := by
  have h := (rising_ratio (N := 4) (t := 1) q (by decide)).symm
  norm_num [Nat.factorial,Nat.ascFactorial,add_assoc] at h
  rw [h]
  ring

theorem upper (hq : 4 ≤ q) (kind : Kind)
    (h : K * dim q 1 kind ≤ dim q 3 kind) : 6*K ≤ (q+1)*(q+2) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  rw [mul_assoc]
  have hf := falling q
  have hb := rising q
  have hle : (q-1)*(q-2)*q ≤ (q+1)*(q+2)*q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  cases kind <;> simp only [dim,Nat.choose_one_right,Nat.add_sub_cancel,
    show q+3-1 = q+2 by omega] at h <;> omega

theorem envelope_proof (hu : 4 ≤ u) (huq : u ≤ q) (hd : Ordinary u) (kind : Kind) :
    ∃ J, optimum q 4 1 kind J ∧ 0 < J ∧
      (u-1)*(u-2) ≤ 6*J ∧ 6*J ≤ (q+1)*(q+2) := by
  obtain ⟨D⟩ := witness hu hd
  obtain ⟨J,hJ,lo,hi⟩ := ThreeRates.bounds (by decide) (by decide) hu huq D kind
  obtain ⟨hp,_,he⟩ := dimension D
  rw [Nat.choose_one_right] at he
  change u.choose 3 / u * u = u.choose 3 at he
  refine ⟨J,hJ,hp.trans_le lo,?_,upper (hu.trans huq) kind hi⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < u by omega)
  rw [← falling,mul_assoc]
  exact (congrArg (6 * ·) he.symm).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo))

end ParticleLoss.FourRates
