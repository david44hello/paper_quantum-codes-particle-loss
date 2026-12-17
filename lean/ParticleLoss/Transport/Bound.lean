/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transport.Weights
public import ParticleLoss.Transport.Jensen
import Mathlib.Tactic

/-! # The converse from entropy contraction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Transport
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

omit [DecidableEq A] in
theorem size_pos (M : Matrix A A ℂ) (hm : Density M) : 0 < Fintype.card A := by
  by_contra! h
  have : IsEmpty A := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  exact zero_ne_one ((trace_eq_zero_of_isEmpty M).symm.trans hm.2)

theorem ratio_value (hf : Further V R d) (he : 0 < Fintype.card E) :
    d = (Fintype.card A : ℝ) / Fintype.card E :=
  (eq_div_iff (by exact_mod_cast he.ne')).mpr (trace_ratio_proof hf)

/-- The uniform input goes to the uniform output. -/
theorem uniform_image (hf : Further V R d) (ha : 0 < Fintype.card A) (he : 0 < Fintype.card E) :
    send R ((Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ)) =
      (Fintype.card E : ℂ)⁻¹ • (1 : Matrix E E ℂ) := by
  have hn : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [send, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Finset.smul_sum,
    hf.uniform, smul_smul, ratio_value hf he, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Entropy difference for a density matrix with simulated environment. -/
theorem inequality (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M) :
    coherent R M ≤ Real.log ((Fintype.card A : ℝ) / Fintype.card E) := by
  have hb := density hf.tp M hm
  have he := size_pos _ hb
  have ha := size_pos _ hm
  have hd : 0 < d := by rw [ratio_value hf he]; positivity
  rw [coherent, sum_formula M hm.1.1, sum_formula _ hb.1.1, ← ratio_value hf he]
  exact classical_bound _ _ _ (transition hf M hm hb) hd (probabilities M hm).1
    (probabilities _ hb).2

/-- Relative entropy with respect to the uniform sector state cannot increase. -/
theorem contraction (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M) :
    toUniform (send R M) ≤ toUniform M := by
  have h := inequality hf M hm
  have he := size_pos _ (density hf.tp M hm)
  have ha := size_pos _ hm
  rw [coherent,Real.log_div (by positivity) (by positivity)] at h
  unfold toUniform
  linarith

/-- The converse bound via coherent information. -/
theorem converse [Fintype I] (hn : Normalized V) (hf : Further V R d)
    {W : Fin K → I → ℂ} (h : Corrects V W) :
    K * Fintype.card E ≤ Fintype.card A := by
  by_cases hz : K = 0
  · simp [hz]
  have hp := Nat.pos_of_ne_zero hz
  obtain ⟨G,hc⟩ := recovery_common h
  have hm : Density (rho V W) := (states hn h.1 hc hp).2.2
  have he := size_pos _ (density hf.tp _ hm)
  have ha := size_pos _ hm
  have hi := inequality hf (rho V W) hm
  rw [code_value hn hf h hp, Real.log_le_log_iff (by positivity) (by positivity)] at hi
  exact_mod_cast (le_div_iff₀ (by positivity : 0 < (Fintype.card E : ℝ))).mp hi

end ParticleLoss.Transport
