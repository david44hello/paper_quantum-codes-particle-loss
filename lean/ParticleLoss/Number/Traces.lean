/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Number.Pullback
public import ParticleLoss.Number.Orthogonal
import Mathlib.Tactic

/-! # Trace identities and equality in the spectral bound -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Number
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexConjugate ComplexOrder
variable {A E I J : Type} {K n : ℕ}
variable [Fintype A] [Fintype E] [Fintype J]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ}

theorem trace_pair [DecidableEq A] [DecidableEq E] (hf : Further V R d) (hc : Common V W G)
    (hp : 0 < K) (he : 0 < Fintype.card E) (eq : K * Fintype.card E = Fintype.card A)
    (n : ℕ) (r : ℝ) (v : E → ℂ) (hv : Matrix.of G *ᵥ v = (r : ℂ) • v) :
    trace (rho V W * number n R v) = (n : ℂ) * (r * (star v ⬝ᵥ v)) ∧
    trace (number n R v) = (n : ℂ) * (K * (star v ⬝ᵥ v)) := by
  have hK : (K : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd : d = (K : ℝ) := by
    apply mul_right_cancel₀ (show (Fintype.card E : ℝ) ≠ 0 by exact_mod_cast he.ne')
    rw [trace_ratio_proof hf]
    exact_mod_cast eq.symm
  constructor
  · rw [pairing, rho]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, trace_survivors hf hc,
      inv_smul_smul₀ hK, hv, dotProduct_smul, smul_eq_mul]
  · rw [← Matrix.one_mul (number n R v), pairing]
    simp only [Matrix.mul_one, hf.uniform, hd, Complex.ofReal_natCast, smul_mulVec,
      one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Both number traces for a unit eigenmode in the equality case. -/
theorem traces [DecidableEq A] [DecidableEq E] (hf : Further V R d) (hc : Common V W G)
    (hp : 0 < K) (he : 0 < Fintype.card E) (eq : K * Fintype.card E = Fintype.card A)
    (n : ℕ) (r : ℝ) (v : E → ℂ) (hv : Matrix.of G *ᵥ v = (r : ℂ) • v)
    (hu : star v ⬝ᵥ v = 1) :
    trace (rho V W * number n R v) = (n : ℂ) * r ∧ trace (number n R v) = (n : ℂ) * K := by
  simpa only [hu, mul_one] using trace_pair hf hc hp he eq n r v hv

/-- Saturation holds for every vector in the top mode space, even without normalization. -/
theorem saturation [DecidableEq A] [DecidableEq E] (hf : Further V R d) (hc : Common V W G)
    (hp : 0 < K) (he : 0 < Fintype.card E) (eq : K * Fintype.card E = Fintype.card A)
    (n : ℕ) (r : ℝ) (hr : Highest (Matrix.of G) r) (v : E → ℂ)
    (hv : Matrix.of G *ᵥ v = (r : ℂ) • v) :
    trace ((((r : ℂ) / K) • 1 - rho V W) * number n R v) = 0 ∧
    (((r : ℂ) / K) • 1 - rho V W) * number n R v = 0 ∧
    LinearMap.range (number n R v).mulVecLin ≤
      Module.End.eigenspace (rho V W).mulVecLin ((r : ℂ) / K) := by
  obtain ⟨h₁,h₂⟩ := trace_pair hf hc hp he eq n r v hv
  have ht : trace ((((r : ℂ) / K) • 1 - rho V W) * number n R v) = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, h₁, h₂,
      smul_eq_mul]
    have hK : (K : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    <;> ring
  have hz := (zero_trace _ _ (upper hc hp r hr) (positive n R v) ht).1
  refine ⟨ht, hz, ?_⟩
  rintro _ ⟨x,rfl⟩
  have hx := congrArg (fun M => M *ᵥ x) hz
  simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec,
    sub_eq_zero] at hx
  exact eigen_iff.mpr hx.symm

/-- Every mode creation over a residual occupation belongs to the top survivor space. -/
theorem top_lift [DecidableEq A] [DecidableEq E] (hf : Further V R d) (hc : Common V W G)
    (hp : 0 < K) (he : 0 < Fintype.card E) (eq : K * Fintype.card E = Fintype.card A)
    (r : ℝ) (hr : Highest (Matrix.of G) r) (v : E → ℂ)
    (hv : Matrix.of G *ᵥ v = (r : ℂ) • v) (j : J) :
    (R j)ᴴ *ᵥ v ∈ Module.End.eigenspace (rho V W).mulVecLin ((r : ℂ) / K) := by
  have hs := (saturation hf hc hp he eq 1 r hr v hv).2.2
  rw [range_number Nat.one_pos] at hs
  exact hs (Submodule.subset_span ⟨j,rfl⟩)

end ParticleLoss.Number
