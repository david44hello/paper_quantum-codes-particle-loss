/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Dilation.Stack
import Mathlib.Tactic

/-! # Ordinary partial trace and conditional entropy -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Dilation
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E] [DecidableEq J]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem slice_left (B : Matrix (E × J) (E × J) ℂ) (j : J) (e : E) (p : E × J) :
    (slice E j * B) e p = B (e,j) p := by
  simp [Matrix.mul_apply, slice, ite_mul]

/-- Coordinate evaluation of the partial trace as a Kraus channel. -/
theorem slice_sum (B : Matrix (E × J) (E × J) ℂ) :
    send (slice E) B = partialState B := by
  ext e f
  rw [send, Matrix.sum_apply]
  change _ = ∑ j, B (e,j) (f,j)
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  simp only [slice_left, conjTranspose_apply]
  simp [slice, mul_ite]

theorem slice_tp (E J : Type) [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] :
    ∑ j : J, (slice E j)ᴴ * slice E j = 1 := by
  ext ⟨e,j⟩ ⟨f,k⟩
  by_cases ef : e = f <;> by_cases jk : j = k <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, slice, Matrix.one_apply, ite_and,
      mul_ite, ite_mul, ef, jk, eq_comm (a := f) (b := e), eq_comm (a := k) (b := j)]

theorem slice_uniform (E J : Type) [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] :
    ∑ j : J, slice E j * (slice E j)ᴴ = (Fintype.card J : ℂ) • 1 := by
  have h := slice_sum (1 : Matrix (E × J) (E × J) ℂ)
  simp only [send, Matrix.mul_one] at h
  rw [h]
  ext e f
  simp [partialState, Matrix.one_apply]

theorem simulate (x : E × J → ℂ) :
    partialState (output (copyLabel E J x)) =
      Matrix.of (ParticleLoss.marginal (copyLabel E J x) (copyLabel E J x)) := by
  ext e f
  simp only [partialState, output, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
    ← starRingEnd_apply, ParticleLoss.marginal, Fintype.sum_prod_type, copyLabel]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : e = f
  · subst f
    simp [ite_mul, mul_ite]
  · simp [ite_mul, mul_ite, h, Ne.symm h]

/-- Partial trace satisfies the further-trace conditions for the split
which copies the retained index. -/
theorem partial_further (E J : Type) [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] :
    Further (copyLabel E J) (slice E) (Fintype.card J) := by
  refine ⟨slice_tp E J, ?_, ?_⟩
  · rw [Complex.ofReal_natCast]
    exact slice_uniform E J
  · intro x
    exact (slice_sum _).trans (simulate x)

/-- Conditional entropy is concave on all bipartite density matrices. -/
theorem conditional_concave (E J : Type) [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] :
    ConcaveOn ℝ {B : Matrix (E × J) (E × J) ℂ | Density B} conditional := by
  have h : conditional = coherent (slice E : J → _) := by
    funext B
    rw [coherent,conditional,slice_sum]
  rw [h]
  exact Variational.concave (partial_further E J)

end ParticleLoss.Dilation
