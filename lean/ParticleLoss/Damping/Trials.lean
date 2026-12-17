/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Damping.Model
public import ParticleLoss.SquareFree.Statements
public import ParticleLoss.Boson.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Damping
open Finset Nested
open scoped ComplexConjugate
variable {q N t : ℕ} {I A E : Type} {γ : ℝ}

/-- Erasing tensor positions related by a permutation gives the same
survivor density, including all coherences in signed coordinates. -/
theorem sign_cancels_proof [Fintype E] (V : Split I A E) (neg : Bool)
    (v w : I → ℂ) (a b : A) :
    traceLost (permuted V neg) v w a b = traceLost V v w a b := by
  cases neg <;> simp [traceLost, permuted]

/-- Grouping the independent particle trials by their count.
The signs may depend arbitrarily on the erased positions. -/
theorem independent_proof [Fintype E] (γ : ℝ) (neg : Sector N t → Bool) (V : Split I A E)
    (v w : I → ℂ) (a b : A) :
    countBlock γ neg V v w a b = (probability γ N t : ℂ) * traceLost V v w a b := by
  have mask (P : Sector N t) : trial γ P.val = γ^t * (1-γ)^(N-t) := by
    simp [trial, Finset.card_compl, P.property]
  simp only [countBlock, mask, sign_cancels_proof, sum_const, card_univ,
    sector_card, nsmul_eq_mul, probability, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  ring

theorem count_law_proof (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (N : ℕ) :
    (∀ t, 0 ≤ probability γ N t) ∧ ∑ t ∈ range (N+1), probability γ N t = 1 := by
  constructor
  · intro t
    unfold probability
    have : 0 ≤ 1-γ := sub_nonneg.mpr h₁
    positivity
  · calc
      _ = (γ + (1-γ))^N := by
        rw [add_pow]
        apply sum_congr rfl
        intro t _
        unfold probability
        ring
      _ = 1 := by simp

theorem block_trace [Fintype I] [Fintype A] [Fintype E] (γ : ℝ) (neg : Sector N t → Bool)
    {V : Split I A E} (hV : Bound.Normalized V) (v : I → ℂ)
    (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y, countBlock γ neg V v v Y Y) = (probability γ N t : ℂ) := by
  simp_rw [independent_proof, traceLost]
  rw [← mul_sum, hV v, hv, mul_one]

/-- For unit input the trace of the count block is its probability in
both square-free sectors. Includes zero and full loss. -/
theorem square_trace_proof (ht : t ≤ N) (γ : ℝ) (neg : Sector N t → Bool) (fermion : Bool)
    (v : Sector q N → ℂ) (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y, countBlock γ neg (splitLoss q N t fermion) v v Y Y) = (probability γ N t : ℂ) := by
  exact block_trace γ neg (SquareFree.normalized_split ht fermion) v hv

theorem boson_trace_proof (ht : t ≤ N) (γ : ℝ) (v : Boson.Occ q N → ℂ)
    (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y, countBlock γ (fun _ : Sector N t => false) (Boson.splitLoss q N t) v v Y Y) =
      (probability γ N t : ℂ) := by
  exact block_trace γ (fun _ : Sector N t => false) (Boson.normalized_split ht) v hv

end ParticleLoss.Damping
