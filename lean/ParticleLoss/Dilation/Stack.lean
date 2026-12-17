/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Dilation.Model
public import ParticleLoss.Variational.Statements
import Mathlib.Tactic

/-! # The dilation is an isometry with the specified partial trace -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Dilation
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E] [DecidableEq J]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

omit [DecidableEq E] [DecidableEq J] in
/-- Stacking the Kraus matrices of a trace-preserving operation gives an isometry. -/
theorem isometry (ht : ∑ k, (R k)ᴴ * R k = 1) :
    (stack R)ᴴ * stack R = 1 := by
  rw [← ht]
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, stack,
    conjTranspose_apply, Matrix.of_apply]
  rw [sum_comm]

omit [DecidableEq A] [DecidableEq E] [DecidableEq J] in
/-- Ordinary partial trace over the appended label gives the specified channel. -/
theorem marginal (R : J → Matrix E A ℂ) (M : Matrix A A ℂ) :
    partialState (joint R M) = send R M := by
  ext e f
  simp only [partialState, joint, stack, send, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply]

/-- Dilation preserves normalization, every nonzero multiplicity and entropy. -/
theorem preserves (ht : ∑ k, (R k)ᴴ * R k = 1) (M : Matrix A A ℂ) (hm : Density M) :
    Density (joint R M) ∧ (∀ z : ℂ, z ≠ 0 → mult (joint R M) z = mult M z) ∧
      entropy (joint R M) = entropy M := by
  have hs := isometry ht
  have hd : Density (joint R M) := by
    refine ⟨hm.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [joint, trace_mul_cycle, hs, Matrix.one_mul, hm.2]
  have hmul (z : ℂ) (hz : z ≠ 0) : mult (joint R M) z = mult M z := by
    have he := le_antisymm (product_le (stack R * M) (stack R)ᴴ z hz)
      (product_le (stack R)ᴴ (stack R * M) z hz)
    rw [← Matrix.mul_assoc (stack R)ᴴ, hs, Matrix.one_mul] at he
    exact he
  refine ⟨hd, hmul, ?_⟩
  have h := repeat_entropy (joint R M) M hd.1.1 hm (K := 1) Nat.one_pos (by
    intro r hr
    simpa using hmul r (Complex.ofReal_ne_zero.mpr hr))
  simpa using h

/-- The entropy difference is the conditional entropy of the new label
given the simulated environment. -/
theorem identity (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M) :
    coherent R M = conditional (joint R M) := by
  rw [coherent, conditional, Dilation.marginal, (preserves hf.tp M hm).2.2]

end ParticleLoss.Dilation
