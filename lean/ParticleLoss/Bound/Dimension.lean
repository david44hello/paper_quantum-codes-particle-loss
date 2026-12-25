/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Kraus
public import ParticleLoss.Bound.Residual
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype A] [Fintype E]

variable {V : Split I A E} {W : Fin K → I → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ} {G : E → E → ℂ}

theorem trace_square (M : Matrix E A ℂ) :
    (trace (M * Mᴴ)).re = ∑ e, ∑ a, Complex.normSq (M e a) := by
  simp [Matrix.trace, Matrix.mul_apply, ← starRingEnd_apply, Complex.mul_conj]

theorem trace_nonneg (M : Matrix E A ℂ) : 0 ≤ (trace (M * Mᴴ)).re := by
  rw [trace_square]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem trace_vanish (M : Matrix E A ℂ) (h : (trace (M * Mᴴ)).re = 0) : M = 0 := by
  rw [trace_square] at h
  ext e a
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg (fun j _ => Complex.normSq_nonneg (M i j)))).mp h e (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (M e j))).mp he a (mem_univ _))

variable [Fintype I]

theorem common_trace (hn : Normalized V) (hw : Orth W) (hc : Common V W G)
    (hp : 0 < K) : trace (Matrix.of G) = 1 := by
  let k : Fin K := ⟨0,hp⟩
  have he (e : E) : G e e = ∑ a, V (W k) a e * conj (V (W k) a e) := by
    simpa [marginal] using (hc k k e e).symm
  simp only [Matrix.trace, diag_apply, of_apply, he]
  rw [Finset.sum_comm, hn (W k), hw k k, ite_eq_left rfl]

theorem common_purity_pos (ht : trace (Matrix.of G) = 1) :
    0 < (trace (Matrix.of G * (Matrix.of G)ᴴ)).re := by
  refine lt_of_le_of_ne (trace_nonneg _) ?_
  intro h
  rw [trace_vanish _ h.symm, trace_zero] at ht
  exact zero_ne_one ht

variable [Fintype J] [DecidableEq A] [DecidableEq E]

theorem common_bound_proof (hn : Normalized V) (hf : Further V R d)
    (hw : Orth W) (hc : Common V W G) :
    K * Fintype.card E ≤ Fintype.card A := by
  by_cases hz : K = 0
  · simp [hz]
  have hp := common_purity_pos (common_trace hn hw hc (Nat.pos_of_ne_zero hz))
  have hsum : 0 ≤ (∑ i, trace (defect R (survivorSum V W) G i *
      (defect R (survivorSum V W) G i)ᴴ)).re := by
    rw [Complex.re_sum]
    exact sum_nonneg fun _ _ => trace_nonneg _
  rw [residual_proof hf hc] at hsum
  have hmul : 0 ≤ (d - K) * (trace (Matrix.of G * (Matrix.of G)ᴴ)).re := by
    simpa [Complex.mul_re] using hsum
  have hk := sub_nonneg.mp (nonneg_of_mul_nonneg_left hmul hp)
  have hle := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (Fintype.card E))
  rw [trace_ratio_proof hf] at hle
  exact_mod_cast hle

theorem code_bound_proof (hn : Normalized V) (hf : Further V R d) (h : Corrects V W) :
    K * Fintype.card E ≤ Fintype.card A := by
  obtain ⟨G, hc⟩ := recovery_common_proof h
  exact common_bound_proof hn hf h.1 hc

theorem intertwine_proof (hn : Normalized V) (hf : Further V R d)
    (hw : Orth W) (hc : Common V W G) (hp : 0 < K)
    (heq : K * Fintype.card E = Fintype.card A) (i : J) :
    R i * survivorSum V W = Matrix.of G * R i := by
  have ht := common_trace hn hw hc hp
  have hpos : 0 < Fintype.card E := by
    by_contra! hz
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    rw [trace_eq_zero_of_isEmpty] at ht
    exact zero_ne_one ht
  have hd : d = (K : ℝ) := by
    apply mul_right_cancel₀ (show (Fintype.card E : ℝ) ≠ 0 by exact_mod_cast hpos.ne')
    rw [trace_ratio_proof hf]
    exact_mod_cast heq.symm
  have h := congrArg Complex.re (residual_proof hf hc)
  rw [hd, Complex.ofReal_natCast, sub_self, zero_mul, Complex.zero_re, Complex.re_sum] at h
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    trace_nonneg (defect R (survivorSum V W) G j))).mp h i (mem_univ _)
  exact sub_eq_zero.mp (trace_vanish _ hi)

end ParticleLoss.Bound
