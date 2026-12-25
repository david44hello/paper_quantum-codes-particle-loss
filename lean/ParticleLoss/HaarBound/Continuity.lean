/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HaarBound.Model
public import ParticleLoss.Haar.Statements
import Mathlib.Tactic

/-! # Continuity at positive semidefinite states -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HaarBound
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Input
open ParticleLoss.Haar
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q N t K : ℕ} {A E I J : Type}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem density_closed (A : Type) [Fintype A] :
    IsClosed {M : Matrix A A ℂ | Density M} :=
  Matrix.posSemidef_is_closed.inter (isClosed_eq continuous_id.matrix_trace continuous_const)

theorem spectrum_bound (M : Matrix A A ℂ) (h : Density M) :
    spectrum ℝ M ⊆ Set.Icc (0:ℝ) 1 := by
  rw [h.1.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  obtain ⟨hn,hs⟩ := probabilities M h
  exact ⟨hn i,(single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq hs⟩

theorem entropy_trace (M : Matrix A A ℂ) (h : Density M) :
    entropy M = (trace (cfc Real.negMulLog M)).re := by
  rw [sum_formula M h.1.1,h.1.1.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,trace_diagonal]
  simp only [Function.comp_apply,Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _ |>.symm

/-- Entropy is continuous on density matrices, including singular ones. -/
theorem entropy_cont (A : Type) [Fintype A] [DecidableEq A] :
    ContinuousOn entropy {M : Matrix A A ℂ | Density M} := by
  have hc : ContinuousOn (fun M : Matrix A A ℂ => cfc Real.negMulLog M) {M | Density M} :=
    ContinuousOn.cfc' (isCompact_Icc (a := (0:ℝ)) (b := 1)) Real.negMulLog continuousOn_id
      (fun M h => spectrum_bound M h) (fun _ h => (show Density _ from h).1.1)
      Real.continuous_negMulLog.continuousOn
  have ht : Continuous (fun M : Matrix A A ℂ => (trace M).re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (ht.comp_continuousOn hc).congr fun M h => entropy_trace M h

omit [DecidableEq I] [DecidableEq A] [Fintype A] in
theorem send_cont (F : J → Matrix A I ℂ) : Continuous (send F) :=
  continuous_finsetSum univ fun _ _ => (continuous_const.matrix_mul continuous_id).matrix_mul
    continuous_const

/-- The information of a split is continuous on density matrices. -/
theorem info_cont (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d) :
    ContinuousOn (info V) {M : Matrix I I ℂ | Density M} := by
  have ha : Set.MapsTo (send (keep V)) {M | Density M} {M | Density M} :=
    fun M h => (mixed hl hn hf M h).1
  have hb : Set.MapsTo (send (lose V)) {M | Density M} {M | Density M} :=
    fun M h => (mixed hl hn hf M h).2.1
  exact ((entropy_cont A).comp (send_cont (keep V)).continuousOn ha).sub
    ((entropy_cont E).comp (send_cont (lose V)).continuousOn hb)

end ParticleLoss.HaarBound
