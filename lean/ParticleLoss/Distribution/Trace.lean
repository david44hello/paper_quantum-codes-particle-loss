/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Distribution.Mass
import Mathlib.Tactic

/-! # The normalized degree-one trace test -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Distribution
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

theorem hs_sum {ι : Type} (s : Finset ι) (X : Endo q n) (Y : ι → Endo q n) :
    hs X (∑ i ∈ s, Y i) = ∑ i ∈ s, hs X (Y i) := by
  simp only [hs,Matrix.mul_sum,trace_sum]

theorem hs_smul (X Y : Endo q n) (a : ℂ) : hs X (a • Y) = a * hs X Y := by
  rw [hs,hs,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem hs_frame (X : Endo q n) :
    (hs X (frame X)).re = ∑ i, ∑ k, Complex.normSq (hs X (OneFrame.unit n i k)) := by
  simp only [frame,hs_sum,hs_smul,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← symmetry X _,← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

/-- Norm formula in terms of the traces of centered one-body generators. -/
theorem norm_formula (hq : 2 ≤ q) (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ) :
    A W 1 = ((dimSym q n:ℝ)/K) / alpha q n *
      ∑ i, ∑ k, Complex.normSq (hs (proj W) (OneFrame.unit n i k)) := by
  rw [← hs_frame,OneFrame.parseval hq hn,hs_smul,Complex.re_ofReal_mul,A]
  have ha := OneFrame.positive hq hn
  field_simp

/-- Vanishing means orthogonality to the entire centered frame. -/
theorem vanishing (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 0 < K) (W : Fin K → Occ q n → ℂ) :
    A W 1 = 0 ↔ ∀ i k, hs (proj W) (OneFrame.unit n i k) = 0 := by
  have hd := dim_pos (by omega : 1 ≤ q) n
  have ha := OneFrame.positive hq hn
  have hp : 0 < ((dimSym q n:ℝ)/K) / alpha q n := by positivity
  rw [norm_formula hq hn,mul_eq_zero,or_iff_right hp.ne']
  constructor
  · intro h i k
    have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h i (mem_univ _)
    exact Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi k (mem_univ _))
  · intro h
    simp [h]

end ParticleLoss.Distribution
