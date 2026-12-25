/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Entropy.Scaling
import Mathlib.Tactic

/-! # Coherent information on the normalized code projector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Entropy
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

/-- The product reference state is normalized and has additive entropy. -/
theorem reference_entropy [DecidableEq E] (G : E → E → ℂ) (hg : Density (Matrix.of G))
    (hp : 0 < K) :
    Density (reference K G) ∧ entropy (reference K G) = entropy (Matrix.of G) + Real.log K := by
  have hs : (reference K G).PosSemidef :=
    (copies_positive K hg.1).smul (inv_card_nonneg K)
  have hk : (K : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨⟨hs,?_⟩,repeat_entropy _ _ hs.1 hg hp ?_⟩
  · have ht : trace (copies K (Matrix.of G)) = (K : ℂ) * trace (Matrix.of G) := by
      simp [trace, Fintype.sum_prod_type, copies]
    rw [reference, trace_smul, ht, hg.2, mul_one, smul_eq_mul, inv_mul_cancel₀ hk]
  · intro r _
    rw [reference, scaled_mult _ _ hp, copies_mult]

/-- Purity gives equal survivor and joint reference-environment entropies. -/
theorem purified [Fintype I] [DecidableEq A] [DecidableEq E] (hn : Normalized V)
    (hw : Orth W) (hc : Common V W G) (hp : 0 < K) :
    entropy (rho V W) = entropy (reference K G) ∧
    entropy (reference K G) - entropy (Matrix.of G) = Real.log K := by
  obtain ⟨hg,ht,hs,_⟩ := states hn hw hc hp
  have hd : Density (Matrix.of G) := ⟨hg,ht⟩
  have hsum := repeat_entropy _ _ hs.1 hd hp
    (fun r hr => (nonzero_spectrum hc hp r (Complex.ofReal_ne_zero.mpr hr)).2)
  rw [hsum, (reference_entropy G hd hp).2, add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

/-- The further trace recovers the common state from the uniform code output. -/
theorem environment [Fintype J] [DecidableEq A] [DecidableEq E]
    {R : J → Matrix E A ℂ} {d : ℝ} (hf : Further V R d) (hc : Common V W G) (hp : 0 < K) :
    send R (rho V W) = Matrix.of G := by
  have hk : (K : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [send, rho, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
    trace_survivors hf hc, inv_smul_smul₀ hk]

/-- The coherent information of a positive-dimensional correcting code. -/
theorem code_value [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq E]
    {R : J → Matrix E A ℂ} {d : ℝ} (hn : Normalized V) (hf : Further V R d)
    (h : Corrects V W) (hp : 0 < K) :
    coherent R (rho V W) = Real.log K := by
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨hs,ht⟩ := purified hn h.1 hc hp
  rw [coherent, environment hf hc hp, hs, ht]

end ParticleLoss.Entropy
