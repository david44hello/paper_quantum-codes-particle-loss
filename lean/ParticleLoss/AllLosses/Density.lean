/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllLosses.Model
public import ParticleLoss.Covariance.Statements
import Mathlib.Tactic

/-! # Normalization without a further partial trace -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllLosses
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open ParticleLoss.Covariance ParticleLoss.Power ParticleLoss.Raw ParticleLoss.Tensor
open scoped ComplexOrder ComplexConjugate
variable {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {q N m t : ℕ} {X : Modes q}

omit [DecidableEq A] [DecidableEq E] in
theorem outputs_proof (hl : LinearSplit V) (hn : Normalized V)
    (M : Matrix I I ℂ) (hm : Density M) : Both V M := by
  obtain ⟨x,hx⟩ := decompose M hm
  constructor
  · refine ⟨posSemidef_sum _ fun k _ => hm.1.mul_mul_conjTranspose_same (keep V k), ?_⟩
    rw [← hm.2, hx, send_sum, trace_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(pure_outputs hl _).1, norm_trace hn]
  · refine ⟨posSemidef_sum _ fun k _ => hm.1.mul_mul_conjTranspose_same (lose V k), ?_⟩
    rw [← hm.2, hx, send_sum, trace_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(pure_outputs hl _).2, ← norm_trace hn]
    simp only [Matrix.trace, diag_apply, of_apply, ParticleLoss.marginal, output,
      Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply]
    exact sum_comm

theorem boson_proof (ht : t ≤ N) (M : Matrix (Boson.Occ q N) (Boson.Occ q N) ℂ)
    (hm : Density M) : Both (Boson.splitLoss q N t) M :=
  outputs_proof (boson_linear q N t) (Boson.normalized_split ht) M hm

theorem square_free_proof (ht : t ≤ N) (fermion : Bool)
    (M : Matrix (Nested.Sector q N) (Nested.Sector q N) ℂ)
    (hm : Density M) : Both (Nested.splitLoss q N t fermion) M :=
  outputs_proof (square_free_linear q N t fermion) (SquareFree.normalized_split ht fermion) M hm

/-- Rectangular isometries preserve nonzero spectral multiplicities. -/
theorem into_larger {B : Type} [Fintype B] [DecidableEq B] (P : Matrix B A ℂ)
    (hp : Pᴴ * P = 1) (M : Matrix A A ℂ) (hm : Density M) :
    entropy (P * M * Pᴴ) = entropy M := by
  have h := repeat_entropy (P * M * Pᴴ) M
    (hm.1.mul_mul_conjTranspose_same P).1 hm (K := 1) Nat.one_pos (by
      intro r hr
      have hz := Complex.ofReal_ne_zero.mpr hr
      have he := le_antisymm (Spectral.product_le (P*M) Pᴴ r hz)
        (Spectral.product_le Pᴴ (P*M) r hz)
      rw [← Matrix.mul_assoc Pᴴ, hp, Matrix.one_mul] at he
      simpa using he)
  simpa using h

end ParticleLoss.AllLosses
