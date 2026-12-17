/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllLosses.Density
import Mathlib.Tactic

/-! # Comparison of the two outputs in larger spaces -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllLosses
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open ParticleLoss.Covariance ParticleLoss.Power ParticleLoss.Raw ParticleLoss.Tensor
open scoped ComplexOrder ComplexConjugate
variable {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {q N m t : ℕ} {X : Modes q}

variable {B D : Type} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
variable {P P' : Matrix B A ℂ} {Q Q' : Matrix D E ℂ} {U : Matrix I I ℂ}

omit [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq D] in
private theorem left_gram (P : Matrix B A ℂ) (Y : Matrix A E ℂ) (hq : Qᴴ * Q = 1) :
    (P * Y * Qᵀ) * (P * Y * Qᵀ)ᴴ = P * (Y * Yᴴ) * Pᴴ := by
  have hc : Qᵀ * (Qᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hq, transpose_one]
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (P*Y), hc, Matrix.mul_one,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq B] [DecidableEq D] in
private theorem pure_pair (lin : LinearSplit V) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (hp' : P'ᴴ * P' = 1) (hq' : Q'ᴴ * Q' = 1) (x : I → ℂ)
    (h : P * Matrix.of (V (U *ᵥ x)) * Qᵀ = P' * Matrix.of (V x) * Q'ᵀ) :
    P * send (keep V) (act U (vecMulVec x (star x))) * Pᴴ =
      P' * send (keep V) (vecMulVec x (star x)) * P'ᴴ ∧
    Q * send (lose V) (act U (vecMulVec x (star x))) * Qᴴ =
      Q' * send (lose V) (vecMulVec x (star x)) * Q'ᴴ := by
  rw [act, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← star_mulVec,
    (pure_outputs lin _).1, (pure_outputs lin _).1, (pure_outputs lin _).2, (pure_outputs lin _).2]
  constructor
  · rw [output, output, ← left_gram P _ hq, ← left_gram P' _ hq', h]
  · have ht := congrArg Matrix.transpose h
    simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at ht
    rw [lost_eq, lost_eq, ← left_gram Q _ hp, ← left_gram Q' _ hp', ht]

/-- The embeddings of the two inputs on the output side may be different. -/
theorem compare (lin : LinearSplit V) (hn : Normalized V) (hu : Uᴴ * U = 1)
    (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) (hp' : P'ᴴ * P' = 1) (hq' : Q'ᴴ * Q' = 1)
    (split : ∀ x, P * Matrix.of (V (U *ᵥ x)) * Qᵀ = P' * Matrix.of (V x) * Q'ᵀ)
    (M : Matrix I I ℂ) (hm : Density M) : Unchanged V U M := by
  have pair : P * send (keep V) (act U M) * Pᴴ = P' * send (keep V) M * P'ᴴ ∧
      Q * send (lose V) (act U M) * Qᴴ = Q' * send (lose V) M * Q'ᴴ := by
    obtain ⟨x,rfl⟩ := decompose M hm
    have hsum (Y : I → Matrix I I ℂ) :
        act U (∑ i, Y i) = ∑ i, act U (Y i) := by
      simp only [act, Matrix.mul_sum, Matrix.sum_mul]
    simp only [hsum, send_sum, Matrix.mul_sum, Matrix.sum_mul]
    have p := fun i => pure_pair lin hp hq hp' hq' (x i) (split (x i))
    exact ⟨sum_congr rfl fun i _ => (p i).1, sum_congr rfl fun i _ => (p i).2⟩
  obtain ⟨a,b⟩ := outputs_proof lin hn M hm
  obtain ⟨a',b'⟩ := outputs_proof lin hn (act U M) (Covariance.invariant hu M hm).1
  have e := (into_larger P hp _ a').symm.trans
    ((congrArg entropy pair.1).trans (into_larger P' hp' _ a))
  have f := (into_larger Q hq _ b').symm.trans
    ((congrArg entropy pair.2).trans (into_larger Q' hq' _ b))
  exact ⟨e, f, congrArg₂ (· - ·) e f⟩

end ParticleLoss.AllLosses
