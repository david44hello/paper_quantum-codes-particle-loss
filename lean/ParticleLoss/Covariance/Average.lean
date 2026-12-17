/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Covariance.Channels
import Mathlib.Tactic

/-! # Coherent information under simultaneous finite averaging -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Covariance
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E} {U : Matrix I I ℂ} {P : Matrix A A ℂ} {Q : Matrix E E ℂ}

/-- Entropy of the uniform state on a nonempty finite sector. -/
theorem uniform_entropy (I : Type) [Fintype I] [DecidableEq I] (hi : 0 < Fintype.card I) :
    entropy (uniform I) = Real.log (Fintype.card I) := by
  have hp : 0 ≤ (Fintype.card I : ℂ)⁻¹ := Spectral.inv_card_nonneg _
  have hm : (uniform I).IsHermitian :=
    (PosSemidef.one.smul hp).1
  have he (i : I) : hm.eigenvalues i = (Fintype.card I : ℝ)⁻¹ := by
    have h := hm.mulVec_eigenvectorBasis i
    have hv := (WithLp.ofLp_eq_zero 2).ne.2 (hm.eigenvectorBasis.orthonormal.ne_zero i)
    let v := (hm.eigenvectorBasis i).ofLp
    change ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) *ᵥ v = hm.eigenvalues i • v at h
    rw [smul_mulVec, one_mulVec] at h
    apply smul_left_injective ℝ hv
    change hm.eigenvalues i • v = _ • v
    rw [← h]
    ext j
    simp [Complex.real_smul]
  rw [sum_formula _ hm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Real.negMulLog,Real.log_inv,neg_mul_neg,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hi.ne' : (Fintype.card I : ℝ) ≠ 0),one_mul]

omit [DecidableEq A] [DecidableEq I] [Fintype A] in
theorem send_mean [Fintype J] {L : Type} [Fintype L] (p : L → ℝ) (F : J → Matrix A I ℂ)
    (X : L → Matrix I I ℂ) :
    send F (∑ l, p l • X l) = ∑ l, p l • send F (X l) := by
  rw [send_sum]
  simp only [send,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

/-- The averaging bound from any finite mixture making both marginals uniform. -/
theorem average_bound [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    {L : Type} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l = 1)
    (u : L → Matrix I I ℂ) (v : L → Matrix A A ℂ) (w : L → Matrix E E ℂ)
    (h : ∀ l, Respects V (u l) (v l) (w l)) (M : Matrix I I ℂ) (hm : Density M)
    (ha : ∑ l, p l • act (v l) (send (keep V) M) = uniform A)
    (he : ∑ l, p l • act (w l) (send (lose V) M) = uniform E) :
    info V M ≤ Real.log (Fintype.card A) - Real.log (Fintype.card E) := by
  let X := fun l => act (u l) M
  have hx (l : L) : Density (X l) := (invariant (h l).input M hm).1
  have hi (l : L) : info V (X l) = info V M := (information hl hn hf (h l) M hm).2.2
  have hle := (Input.concave hl hn hf).le_map_sum (p := X) (w := p)
    (fun l _ => hp l) hs (fun l _ => hx l)
  have hA : send (keep V) (∑ l, p l • X l) = uniform A := by
    rw [send_mean, ← ha]
    exact sum_congr rfl fun l _ => congrArg (p l • ·) (channels hl (h l) M hm).1
  have hE : send (lose V) (∑ l, p l • X l) = uniform E := by
    rw [send_mean, ← he]
    exact sum_congr rfl fun l _ => congrArg (p l • ·) (channels hl (h l) M hm).2
  obtain ⟨h₁,h₂,_⟩ := mixed hl hn hf M hm
  simp only [hi, ← Finset.sum_smul, hs, one_smul] at hle
  unfold info at hle
  rw [hA, hE, uniform_entropy A (Transport.size_pos _ h₁),
    uniform_entropy E (Transport.size_pos _ h₂)] at hle
  exact hle

end ParticleLoss.Covariance
