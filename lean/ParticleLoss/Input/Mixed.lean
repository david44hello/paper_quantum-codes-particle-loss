/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Input.Model
public import ParticleLoss.Dilation.Statements
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Linear extension from rank-one inputs to density matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Input
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {q N t K : ℕ} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E}

omit [DecidableEq A] [DecidableEq E] in
/-- On a rank-one input both channels recover the split amplitude formulas. -/
theorem pure_outputs (hl : LinearSplit V) (x : I → ℂ) :
    send (keep V) (vecMulVec x (star x)) = output (V x) ∧
    send (lose V) (vecMulVec x (star x)) = Matrix.of (ParticleLoss.marginal (V x) (V x)) := by
  have hk (e : E) (a : A) : (keep V e *ᵥ x) a = V x a e := (hl x a e).symm
  have hlost (a : A) (e : E) : (lose V a *ᵥ x) e = V x a e := (hl x a e).symm
  constructor
  · ext a b
    simp only [send, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,
      star_star, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, hk, output,
      Matrix.mul_apply, of_apply, conjTranspose_apply]
  · ext e f
    simp only [send, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,
      star_star, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, hlost, of_apply,
      ParticleLoss.marginal, starRingEnd_apply]

open scoped MatrixOrder in
theorem decompose (M : Matrix I I ℂ) (hm : Density M) :
    ∃ x : I → I → ℂ, M = ∑ i, vecMulVec (x i) (star (x i)) := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.1.nonneg
  refine ⟨Bᴴ.col, ?_⟩
  rw [hb, Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, col_apply,
    conjTranspose_apply, star_star]

omit [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem send_sum {L : Type} [Fintype L] [Fintype J] (F : J → Matrix A I ℂ)
    (M : L → Matrix I I ℂ) : send F (∑ l, M l) = ∑ l, send F (M l) := by
  simp only [send, Matrix.mul_sum, Matrix.sum_mul]
  rw [sum_comm]

omit [DecidableEq E] [DecidableEq A] [DecidableEq I] in
theorem norm_trace (hn : Normalized V) (x : I → ℂ) :
    trace (output (V x)) = trace (vecMulVec x (star x)) := by
  rw [trace_vecMulVec]
  simpa only [output, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, dotProduct, Pi.star_apply, starRingEnd_apply] using hn x

/-- Simulating the complementary output on all mixed input states. -/
theorem mixed [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    (M : Matrix I I ℂ) (hm : Density M) :
    Density (send (keep V) M) ∧ Density (send (lose V) M) ∧
    send R (send (keep V) M) = send (lose V) M := by
  obtain ⟨x,hx⟩ := decompose M hm
  have ha : Density (send (keep V) M) := by
    refine ⟨posSemidef_sum _ fun k _ => hm.1.mul_mul_conjTranspose_same (keep V k), ?_⟩
    rw [← hm.2,hx,send_sum,trace_sum,trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(pure_outputs hl _).1, norm_trace hn]
  have he : send R (send (keep V) M) = send (lose V) M := by
    rw [hx, send_sum, send_sum, send_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(pure_outputs hl _).1, (pure_outputs hl _).2]
    exact hf.simulate _
  exact ⟨ha,he ▸ Transport.density hf.tp _ ha,he⟩

end ParticleLoss.Input
