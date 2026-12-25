/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinKernel.Coordinates
import Mathlib.Tactic

/-! # Equivariant isometry onto the kernel -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinKernel
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

/-- Change the survivor degree in the general covariance identity to n. -/
theorem split_action (h : SU U) (v : H (n+n)) :
    Binary.split n n (sym U (n+n) *ᵥ v) = sym U n * Binary.split n n v * (sym U n)ᵀ := by
  let T (m : ℕ) (w : H (n+n)) : Matrix (Occ 2 m) (Occ 2 n) ℂ :=
    Matrix.of fun Y Z => ∑ B, cut 2 (n+n) n m Y Z B * w B
  have hg (m : ℕ) (hm : n+n-n = m) :
      T m (sym U (n+n) *ᵥ v) = sym U m * T m v * (sym U n)ᵀ := by
    subst m
    exact (SectorAction.boson h.1 (Nat.le_add_left n n)).split v
  exact hg n (Nat.add_sub_cancel n n)

/-- The symmetric tensor embedding intertwines rotation and conjugation. -/
theorem intertwine (h : SU U) (v : H (n+n)) :
    topMap n (sym U (n+n) *ᵥ v) = act (sym U n) (topMap n v) := by
  change Binary.split n n (sym U (n+n) *ᵥ v) * reverse n =
    sym U n * (Binary.split n n v * reverse n) * (sym U n)ᴴ
  rw [split_action h,Matrix.mul_assoc _ (sym U n)ᵀ,(Rotation.dual h n).2]
  simp only [Matrix.mul_assoc]

theorem row_split (v : H (n+n)) (Y : Occ 2 n) :
    (Binary.split n n v).row Y = cut 2 (n+n) n n Y *ᵥ v := rfl

theorem pairing_rows (M A : Op n) :
    trace (Mᴴ * A) = ∑ Y, star (M.row Y) ⬝ᵥ A.row Y := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,dotProduct,Pi.star_apply,
    row_apply]
  rw [sum_comm]

/-- The displayed pullback is the Hilbert–Schmidt adjoint. -/
theorem pull_adjoint (v : H (n+n)) (A : Op n) :
    trace ((topMap n v)ᴴ * A) = star v ⬝ᵥ pull n A := by
  change trace ((Binary.split n n v * reverse n)ᴴ * A) =
    star v ⬝ᵥ ∑ Y, (cut 2 (n+n) n n Y)ᴴ *ᵥ (turn A).row Y
  rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,(reversal n).2,
    pairing_rows,dotProduct_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [row_split,star_mulVec,dotProduct_mulVec]
  rfl

/-- The embedding has a linear left inverse. -/
theorem left_inverse (n : ℕ) : Function.LeftInverse (pull n) (topMap n) := by
  intro v
  change (∑ Y, (cut 2 (n+n) n n Y)ᴴ *ᵥ (turn (topMap n v)).row Y) = v
  simp only [undo,row_split,mulVec_mulVec,← Matrix.sum_mulVec]
  rw [cut_tp rfl,one_mulVec]

/-- The top-spin identification preserves inner products. -/
theorem isometric (v w : H (n+n)) :
    trace ((topMap n v)ᴴ * topMap n w) = star v ⬝ᵥ w := by
  rw [pull_adjoint,left_inverse n]

theorem act_pair (P B A : Op n) (h : Pᴴ * P = 1) :
    trace ((act P B)ᴴ * act P A) = trace (Bᴴ * A) := by
  rw [act,act,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᴴ,h,Matrix.one_mul]

/-- The adjoint also intertwines the actions. -/
theorem pull_action (h : SU U) (A : Op n) :
    pull n (act (sym U n) A) = sym U (n+n) *ᵥ pull n A := by
  let S := sym U (n+n)
  have hs : Sᴴ * S = 1 := (symmetric_laws h.1 (n+n) U).1
  have he (v : H (n+n)) : star (S *ᵥ v) ⬝ᵥ pull n (act (sym U n) A) =
      star (S *ᵥ v) ⬝ᵥ (S *ᵥ pull n A) := by
    rw [← pull_adjoint,show topMap n (S *ᵥ v) = _ from intertwine h v,
      act_pair _ _ _ (symmetric_laws h.1 n U).1,pull_adjoint,star_mulVec,
      ← dotProduct_mulVec,mulVec_mulVec,hs,one_mulVec]
  funext Y
  have hy := he (Sᴴ *ᵥ Pi.single Y 1)
  rw [mulVec_mulVec, mul_eq_one_comm.mp hs,one_mulVec] at hy
  simpa [dotProduct,Pi.single_apply] using hy

end ParticleLoss.SpinKernel
