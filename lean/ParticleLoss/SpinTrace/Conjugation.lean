/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinTrace.Model
public import ParticleLoss.Rotation.Statements
public import ParticleLoss.Input.Statements
import Mathlib.Tactic

/-! # Intertwining arbitrary operators and taking the trace adjoint -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinTrace
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Input
open ParticleLoss.Entropy ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation
open scoped ComplexConjugate
variable {n : ℕ} {U : Power.Modes 2}

theorem cross (x y : H (n+1)) :
    down n (vecMulVec x (star y)) =
      Binary.split n 1 x * (Binary.split n 1 y)ᴴ := by
  have hk (e : Occ 2 1) (a : Occ 2 n) (z : H (n+1)) :
      (loss n e *ᵥ z) a = Binary.split n 1 z a e := (boson_linear 2 (n+1) 1 z a e).symm
  change send (loss n) _ = _
  ext a b
  simp only [send, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,
    star_star, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, hk, Matrix.mul_apply,
    conjTranspose_apply]

theorem cross_action (h : SU U) (x y : H (n+1)) :
    down n (act (sym U (n+1)) (vecMulVec x (star y))) =
    act (sym U n) (down n (vecMulVec x (star y))) := by
  have hr := SectorAction.boson h.1 (Nat.succ_pos n)
  have hs (v : H (n+1)) : Binary.split n 1 (sym U (n+1) *ᵥ v) =
      sym U n * Binary.split n 1 v * (sym U 1)ᵀ := hr.split v
  have ht : (sym U 1)ᵀ * ((sym U 1)ᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hr.right, transpose_one]
  rw [act,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← star_mulVec,cross,cross,hs,hs,
    conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (_ * _) _ ((sym U 1)ᵀ)ᴴ,
    ht,Matrix.mul_one,conjTranspose_mul,act]
  simp only [Matrix.mul_assoc]

/-- Equivariance on every operator under conjugation. -/
theorem equivariant (h : SU U) (A : Op (n+1)) :
    down n (act (sym U (n+1)) A) = act (sym U n) (down n A) := by
  have he : A = ∑ i, vecMulVec (A.col i) (star (Pi.single i 1)) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  have ha {m : ℕ} (F : Occ 2 (n+1) → Op m) :
      act (sym U m) (∑ i, F i) = ∑ i, act (sym U m) (F i) := by
    simp only [act,Matrix.mul_sum,Matrix.sum_mul]
  rw [he,ha,map_sum,map_sum,ha]
  exact sum_congr rfl fun i _ => cross_action h _ _

/-- Hilbert–Schmidt adjoint identity. -/
theorem adjoint (A : Op (n+1)) (X : Op n) :
    trace ((down n A)ᴴ * X) = trace (Aᴴ * up n X) := by
  change trace ((send (loss n) A)ᴴ * X) = _
  simp only [send, up, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

end ParticleLoss.SpinTrace
