/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Covariance.Model
public import ParticleLoss.Input.Statements
import Mathlib.Tactic

/-! # Mode covariance for the two density matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Covariance
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E} {U : Matrix I I ℂ} {P : Matrix A A ℂ} {Q : Matrix E E ℂ}

/-- Unitary conjugation preserves density and entropy. -/
theorem invariant (hu : Uᴴ * U = 1) (M : Matrix I I ℂ) (hm : Density M) :
    Density (act U M) ∧ entropy (act U M) = entropy M := by
  have hd : Density (act U M) := by
    refine ⟨hm.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [act, trace_mul_cycle, hu, Matrix.one_mul, hm.2]
  have h := repeat_entropy (act U M) M hd.1.1 hm (K := 1) Nat.one_pos (by
    intro r hr
    have hz := Complex.ofReal_ne_zero.mpr hr
    have he := le_antisymm (Spectral.product_le (U*M) Uᴴ r hz)
      (Spectral.product_le Uᴴ (U*M) r hz)
    rw [← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul] at he
    simpa [act] using he)
  exact ⟨hd,by simpa using h⟩

omit [DecidableEq A] in
theorem apply_left (P : Matrix A A ℂ) (X : Matrix A E ℂ) (h : Qᴴ * Q = 1) :
    (P * X * Qᵀ) * (P * X * Qᵀ)ᴴ = act P (X * Xᴴ) := by
  have hq : Qᵀ * (Qᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, h, transpose_one]
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (P*X), hq, Matrix.mul_one,
    conjTranspose_mul, act]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq E] in
theorem lost_eq (X : A → E → ℂ) :
    Matrix.of (ParticleLoss.marginal X X) = (Matrix.of X)ᵀ * ((Matrix.of X)ᵀ)ᴴ := by
  ext i j
  simp only [ParticleLoss.marginal, Matrix.of_apply, Matrix.mul_apply, transpose_apply,
    conjTranspose_apply, starRingEnd_apply]

theorem pure (hl : LinearSplit V) (h : Respects V U P Q) (x : I → ℂ) :
    send (keep V) (act U (vecMulVec x (star x))) =
      act P (send (keep V) (vecMulVec x (star x))) ∧
    send (lose V) (act U (vecMulVec x (star x))) =
      act Q (send (lose V) (vecMulVec x (star x))) := by
  rw [act, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← star_mulVec,
    (pure_outputs hl _).1, (pure_outputs hl _).1, (pure_outputs hl _).2, (pure_outputs hl _).2]
  constructor
  · rw [output, output, h.split, apply_left P _ h.right]
  · rw [lost_eq, lost_eq, h.split, transpose_mul, transpose_transpose,
      transpose_mul, ← Matrix.mul_assoc, apply_left Q _ h.left]

/-- Covariance for arbitrary density matrices under a compatible change of modes. -/
theorem channels (hl : LinearSplit V) (h : Respects V U P Q) (M : Matrix I I ℂ)
    (hm : Density M) :
    send (keep V) (act U M) = act P (send (keep V) M) ∧
    send (lose V) (act U M) = act Q (send (lose V) M) := by
  obtain ⟨x,rfl⟩ := decompose M hm
  have hsum {D : Type} [Fintype D] (T : Matrix D D ℂ) (Y : I → Matrix D D ℂ) :
      act T (∑ i, Y i) = ∑ i, act T (Y i) := by
    simp only [act, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hsum, send_sum]
  exact ⟨sum_congr rfl fun i _ => (pure hl h (x i)).1,
    sum_congr rfl fun i _ => (pure hl h (x i)).2⟩

/-- Both marginal entropies, hence their difference, are unchanged. -/
theorem information [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    (h : Respects V U P Q) (M : Matrix I I ℂ) (hm : Density M) :
    entropy (send (keep V) (act U M)) = entropy (send (keep V) M) ∧
    entropy (send (lose V) (act U M)) = entropy (send (lose V) M) ∧
    info V (act U M) = info V M := by
  obtain ⟨ha,he,_⟩ := mixed hl hn hf M hm
  obtain ⟨h1,h2⟩ := channels hl h M hm
  simp only [info, h1, h2, (invariant h.left _ ha).2, (invariant h.right _ he).2, and_self]

/-- Mode changes preserve the log K value of the normalized code input. -/
theorem code_value [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    (h : Respects V U P Q) {K : ℕ} {W : Fin K → I → ℂ}
    (hw : Corrects V W) (hp : 0 < K) :
    info V (act U (codeState W)) = Real.log K := by
  obtain ⟨G,hc⟩ := recovery_common hw
  obtain ⟨hm,_,_,hi⟩ := Input.code hl hn hf hw.1 hc hp
  exact (information hl hn hf h _ hm).2.2.trans hi

end ParticleLoss.Covariance
