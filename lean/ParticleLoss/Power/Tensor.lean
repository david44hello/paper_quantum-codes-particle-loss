/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Power.Model
import Mathlib.Tactic

/-! # Tensor powers under products, adjoints and grouping -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Power
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open scoped ComplexConjugate ComplexOrder
variable {q n m t : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {X : Matrix (Fin q) (Fin q) ℂ}

/-- Functoriality of the ordered action. -/
theorem tensor_mul (X Y : Modes q) (n : ℕ) :
    tensor (X * Y) n = tensor X n * tensor Y n := by
  ext i j
  simp only [tensor,of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => prod_mul_distrib

theorem tensor_one (q n : ℕ) : tensor (1 : Modes q) n = 1 := by
  ext Y Z
  simp only [tensor, of_apply, Matrix.one_apply, Fintype.prod_ite_zero, prod_const_one,
    funext_iff]

theorem tensor_star (X : Modes q) (n : ℕ) : tensor Xᴴ n = (tensor X n)ᴴ := by
  ext Y Z
  simp only [tensor,of_apply,conjTranspose_apply,← starRingEnd_apply,map_prod]

/-- Entrywise ordered action preserves inner products. -/
theorem tensor_unitary (hx : Xᴴ * X = 1) (n : ℕ) :
    (tensor X n)ᴴ * tensor X n = 1 := by
  rw [← tensor_star, ← tensor_mul, hx, tensor_one]

theorem tensor_append (X : Modes q) (Y Y' : Tuple q m) (Z Z' : Tuple q t) :
    tensor X (m+t) (Fin.append Y Z) (Fin.append Y' Z') =
      tensor X m Y Y' * tensor X t Z Z' := by
  simp only [tensor,of_apply, Fin.prod_univ_add, Fin.append_left,Fin.append_right]

/-- The two ordered groups transform on their own indices. -/
theorem grouped_action (X : Modes q) (v : Tuple q (m+t) → ℂ) :
    let F := Matrix.of fun Y : Tuple q m => fun Z : Tuple q t => v (Fin.append Y Z)
    (Matrix.of fun Y : Tuple q m => fun Z : Tuple q t =>
      (tensor X (m+t) *ᵥ v) (Fin.append Y Z)) = tensor X m * F * (tensor X t)ᵀ := by
  dsimp only
  ext Y Z
  rw [Matrix.of_apply, mulVec, dotProduct, ← Equiv.sum_comp (Fin.appendEquiv m t),
    Fintype.sum_prod_type, Matrix.mul_apply, sum_comm]
  refine sum_congr rfl fun Z' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl fun Y' _ => ?_
  change tensor X (m+t) (Fin.append Y Z) (Fin.append Y' Z') * v (Fin.append Y' Z') = _
  rw [tensor_append, Matrix.of_apply, transpose_apply, mul_right_comm]

end ParticleLoss.Power
