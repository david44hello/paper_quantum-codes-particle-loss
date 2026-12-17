/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transport.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A scalar integral for the difference of entropies -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Resolvent
open Finset Matrix MeasureTheory ParticleLoss.Transport
open scoped ComplexConjugate ComplexOrder
variable {A E : Type} [Fintype A] [Fintype E] {d : ℝ}

def denominator (s a b : ℝ) : ℝ := s * a + (1-s) * b

/-- Include the continuous endpoint value for a=0. In the case b=0,
a positive input has zero transition weight. -/
def kernel (a b s : ℝ) : ℝ :=
  if a = 0 then b else if b = 0 then 0 else
    (1-s) * (a-b)^2 / denominator s a b

/-- Quadratic expression in a test entry x for a Kraus entry z. -/
def gain (s a b : ℝ) (z x : ℂ) : ℝ :=
  (1-s) * (2 * (conj x * z).re * (a-b) - denominator s a b * Complex.normSq x)

def optimal (s a b : ℝ) (z : ℂ) : ℂ :=
  (((a-b) / denominator s a b : ℝ) : ℂ) * z

def total (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ) (s : ℝ) : ℝ :=
  ∑ j, ∑ i, w j i * kernel (a i) (b j) s

end ParticleLoss.Resolvent
