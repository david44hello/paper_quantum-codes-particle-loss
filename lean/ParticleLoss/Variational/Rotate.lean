/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Variational.Model
public import ParticleLoss.Transport.Statements
import Mathlib.Tactic

/-! # Linearity and change of basis in the test functional -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Variational
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Resolvent
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

omit [DecidableEq A] [DecidableEq E] in
theorem send_mix (R : J → Matrix E A ℂ) (p t : ℝ) (M N : Matrix A A ℂ) :
    send R (p • M + t • N) = p • send R M + t • send R N := by
  simp only [send, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    sum_add_distrib, Finset.smul_sum]

omit [DecidableEq A] [DecidableEq E] in
/-- The trial expression is linear on mixtures for each fixed family. -/
theorem linear (R X : J → Matrix E A ℂ) (s p t : ℝ) (M N : Matrix A A ℂ) :
    trial R X s (p • M + t • N) = p * trial R X s M + t * trial R X s N := by
  rw [trial, trial, trial, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [send_mix]
  simp only [score, pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, trace_add, trace_sub, trace_smul,
    Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

omit [DecidableEq A] [DecidableEq E] in
theorem pair_sum (X Y : Matrix E A ℂ) :
    pair X Y = ∑ j, ∑ i, (conj (X j i) * Y j i).re := by
  simp only [pair, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, ← starRingEnd_apply]
  rw [sum_comm]

theorem rotate_pair (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (hu : U * Uᴴ = 1) (ht : T * Tᴴ = 1) (X Y : Matrix E A ℂ) :
    pair X Y = pair (inBases U T X) (inBases U T Y) := by
  unfold pair inBases
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cancel_basis T ht]
  rw [← Matrix.mul_assoc Xᴴ Y, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, hu,
    Matrix.one_mul]

theorem rotate_score (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (hu : U * Uᴴ = 1) (ht : T * Tᴴ = 1) (s : ℝ)
    (M : Matrix A A ℂ) (B : Matrix E E ℂ) (Z X : Matrix E A ℂ) :
    score s M B Z X = score s (Uᴴ * M * U) (Tᴴ * B * T) (inBases U T Z) (inBases U T X) := by
  unfold score
  rw [rotate_pair U T hu ht X (Z*M - B*Z), rotate_pair U T hu ht X (X*M),
    rotate_pair U T hu ht X (B*X)]
  simp only [inBases, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    cancel_basis U hu, cancel_basis T ht]

theorem entry_score (s : ℝ) (a : A → ℝ) (b : E → ℝ) (Z X : Matrix E A ℂ) :
    score s (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ)) Z X =
      ∑ j, ∑ i, gain s (a i) (b j) (Z j i) (X j i) := by
  simp only [score, pair_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
  simp only [gain, denominator, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Trace pairing in the two spectral bases gives a sum over scalar entries. -/
theorem diagonal_score (M : Matrix A A ℂ) (B : Matrix E E ℂ)
    (hm : M.IsHermitian) (hb : B.IsHermitian) (s : ℝ) (Z X : Matrix E A ℂ) :
    score s M B Z X =
      ∑ j, ∑ i, gain s (hm.eigenvalues i) (hb.eigenvalues j)
        (inBases hm.eigenvectorUnitary hb.eigenvectorUnitary Z j i)
        (inBases hm.eigenvectorUnitary hb.eigenvectorUnitary X j i) := by
  have he := hm.conjStarAlgAut_star_eigenvectorUnitary
  have hf := hb.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at he hf
  rw [rotate_score _ _ hm.eigenvectorUnitary.2.2 hb.eigenvectorUnitary.2.2, he, hf]
  exact entry_score s hm.eigenvalues hb.eigenvalues _ _

end ParticleLoss.Variational
