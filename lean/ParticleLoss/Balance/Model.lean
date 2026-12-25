/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Channel
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Module

/-! # Balancing the loss probabilities of separated occupations

Each index will be a candidate block in the cap-one problem. A coloring
assigns it to at most one logical word. The goal is to prescribe equal
averages on the loss labels with disjoint distributions on the blocks.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

def Probability (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def mix (v : I → J → ℝ) (w : I → ℝ) : J → ℝ :=
  ∑ i, w i • v i

def chosen (X : I → L → J → ℝ) (c : I → L) : I → J → ℝ :=
  fun i => X i (c i)

def cost (r : J → ℝ) : ℝ := ∑ j, (r j)^2

def Smallest (X : I → L → J → ℝ) (c : I → L) (w : I → ℝ) : Prop :=
  Probability w ∧ ∀ (d : I → L) (u : I → ℝ), Probability u →
    cost (mix (chosen X c) w) ≤ cost (mix (chosen X d) u)

def Balanced (p : I → E → ℝ) (μ : Fin K → I → ℝ) : Prop :=
  (∀ k, Probability (μ k)) ∧
  (∀ k l, k ≠ l → ∀ i, μ k i * μ l i = 0) ∧
  ∀ k l, mix p (μ k) = mix p (μ l)

end ParticleLoss.Balance
