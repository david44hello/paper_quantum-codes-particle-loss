/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RecoveryCriterion.Model
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Order

@[expose] public section
noncomputable section

namespace ParticleLoss.RecoveryCriterion
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder

variable {q N t K : ℕ} {I A E : Type} [Fintype A] [Fintype E]
variable [DecidableEq E]

open LinearMap in
theorem inner_inverse (G : Matrix E E ℂ) : ∃ H : Matrix E E ℂ, G * H * G = G := by
  let f := Matrix.toLin' G
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨h,hh⟩ := LinearMap.exists_extend g
  refine ⟨LinearMap.toMatrix' h, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change f (h (f x)) = f x
  have ha : h (f x) = g (f.rangeRestrict x) := DFunLike.congr_fun hh (f.rangeRestrict x)
  rw [ha]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

theorem absorb {G H : Matrix E E ℂ} (X : Matrix A E ℂ)
    (hg : Xᴴ * X = G) (hi : G * H * G = G) : X * H * G = X := by
  have hz : X * (H * G - 1) = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero _ _).mp
    rw [hg, Matrix.mul_sub, ← Matrix.mul_assoc, hi, Matrix.mul_one, sub_self]
  rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz

variable {X : Fin K → Matrix A E ℂ} {G H : Matrix E E ℂ}

theorem action (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j k l : Fin K) :
    operators X H j k * X l = if k = l then X j else 0 := by
  unfold operators
  rw [Matrix.mul_assoc, gram k l]
  by_cases he : k = l
  · rw [ite_eq_left he, ite_eq_left he]
    exact absorb _ (by simpa using gram j j) hi
  · simp [he]

theorem backwards (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j k : Fin K) : (operators X H j k)ᴴ * X j = X k := by
  have he : (X j)ᴴ * X j = G := by simpa using gram j j
  have hs : Gᴴ = G := by rw [← he, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi' := congrArg Matrix.conjTranspose hi
  rw [conjTranspose_mul, conjTranspose_mul, hs, ← Matrix.mul_assoc] at hi'
  unfold operators
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (X j)ᴴ, he]
  exact absorb _ (by simpa using gram k k) hi'

theorem projection_action (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j l : Fin K) :
    projectionSum (operators X H j) * X l = X l := by
  rw [projectionSum, Matrix.sum_mul, sum_eq_single l]
  · rw [Matrix.mul_assoc, action gram hi, ite_eq_left rfl, backwards gram hi]
  · intro k _ hne
    rw [Matrix.mul_assoc, action gram hi, ite_eq_right hne, Matrix.mul_zero]
  · simp

theorem projection_adjoint (R : Fin K → Matrix A A ℂ) :
    (projectionSum R)ᴴ = projectionSum R := by
  simp only [projectionSum, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

theorem projection_square (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j : Fin K) :
    let P := projectionSum (operators X H j)
    P * P = P := by
  let R := operators X H j
  have h (k : Fin K) : R k * projectionSum R = R k := by
    have e := congrArg Matrix.conjTranspose (projection_action gram hi j k)
    rw [conjTranspose_mul, projection_adjoint] at e
    change X j * H * (X k)ᴴ * projectionSum R = X j * H * (X k)ᴴ
    rw [Matrix.mul_assoc, e]
  change (∑ k, (R k)ᴴ * R k) * projectionSum R = ∑ k, (R k)ᴴ * R k
  simp only [Matrix.sum_mul, Matrix.mul_assoc, h]

end ParticleLoss.RecoveryCriterion
