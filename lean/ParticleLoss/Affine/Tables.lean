/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Fibers
import Mathlib.Tactic

/-! # The binary and ternary affine partitions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

private theorem binary_sizes : ∀ k a, (level binary k a).card = 4 := by decide +kernel
private theorem ternary_sizes : ∀ k a, (level ternary k a).card = 3 := by decide +kernel

private theorem binary_sep : ∀ k a l b, (k,a) ≠ (l,b) →
    (level binary k a ∩ level binary l b).card < 3 := by decide +kernel

private theorem ternary_sep : ∀ k a l b, (k,a) ≠ (l,b) →
    (level ternary k a ∩ level ternary l b).card < 2 := by decide +kernel

theorem binary_planes : Uniform planes 4 3 ∧ Full planes ∧
    (∀ k, level binary k 1 = (level binary k 0)ᶜ) ∧
    planes 3 {0,1,2,3} ∧ planes 3 {4,5,6,7} ∧ planes 5 {2,3,4,5} ∧ planes 5 {0,1,6,7} := by
  obtain ⟨h,hf⟩ := fiber_system binary binary_sizes binary_sep (by decide)
  refine ⟨h,hf,?_,⟨0,?_⟩,⟨1,?_⟩,⟨1,?_⟩,⟨0,?_⟩⟩
  · intro k
    ext i
    simp [level]
    omega
  all_goals decide +kernel

theorem ternary_lines : Uniform lines 3 2 ∧ Full lines ∧
    lines 0 {0,1,2} ∧ lines 1 {1,4,7} := by
  obtain ⟨h,hf⟩ := fiber_system ternary ternary_sizes ternary_sep (by decide)
  exact ⟨h,hf,⟨0,by decide +kernel⟩,⟨1,by decide +kernel⟩⟩

end ParticleLoss.Affine
