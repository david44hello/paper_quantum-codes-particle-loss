/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinTrace.Model

/-! # The top-spin embedding in operator coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinKernel
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

/-- Apply the real unitary from the dual to the original degree on
the second tensor factor. The transpose acts on the right. -/
def turn (A : Op n) : Op n := A * (reverse n)ᵀ

/-- Embed the fully symmetric summand and reverse the second factor. -/
def topMap (n : ℕ) : H (n+n) →ₗ[ℂ] Op n where
  toFun v := Binary.split n n v * reverse n
  map_add' v w := by
    have h : Binary.split n n (v+w) = Binary.split n n v + Binary.split n n w := by
      ext Y Z
      simp only [Binary.split,of_apply,Pi.add_apply,mul_add,sum_add_distrib,Matrix.add_apply]
    rw [h,Matrix.add_mul]
  map_smul' a v := by
    have h : Binary.split n n (a • v) = a • Binary.split n n v := by
      ext Y Z
      simp only [Binary.split,of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
        Finset.mul_sum,mul_left_comm]
    rw [h,Matrix.smul_mul,RingHom.id_apply]

/-- Undo the signed reversal and reassemble the two equal groups by
the adjoints of the physical split matrices. -/
def pull (n : ℕ) : Op n →ₗ[ℂ] H (n+n) where
  toFun A := ∑ Y, (cut 2 (n+n) n n Y)ᴴ *ᵥ (turn A).row Y
  map_add' A B := by
    have hr (X Y : Op n) (i : Occ 2 n) : (X + Y).row i = X.row i + Y.row i := rfl
    simp only [turn,Matrix.add_mul,hr,Matrix.mulVec_add,sum_add_distrib]
  map_smul' a A := by
    have hr (X : Op n) (i : Occ 2 n) : (a • X).row i = a • X.row i := rfl
    simp only [turn,Matrix.smul_mul,hr,Matrix.mulVec_smul,RingHom.id_apply,
      Finset.smul_sum]

end ParticleLoss.SpinKernel
