/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HaarBound.Continuity
import Mathlib.Tactic

/-! # Both output averages from the same input orbit -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HaarBound
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Input
open ParticleLoss.Haar
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q N t K : ℕ} {A E I J : Type}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem send_integral (μ : Measure (UG q)) (F : J → Matrix A I ℂ)
    (f : UG q → Matrix I I ℂ) (hf : Integrable f μ) :
    send F (∫ X, f X ∂μ) = ∫ X, send F (f X) ∂μ := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix A A ℂ :=
    { toFun := send F
      map_add' := by
        intro M N
        simp only [send,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
      map_smul' := by
        intro p M
        simp only [send,Matrix.mul_smul,Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  exact (L.toContinuousLinearMap.integral_comp_comm hf).symm

/-- Both marginals of the same averaged input are the corresponding Haar averages. -/
theorem images (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hl : LinearSplit V) {U : Modes q → Matrix I I ℂ} {P : Modes q → Matrix A A ℂ}
    {Q : Modes q → Matrix E E ℂ} (h : Triple V U P Q) (M : Matrix I I ℂ) (hm : Density M) :
    send (keep V) (Haar.average μ U M) = Haar.average μ P (send (keep V) M) ∧
    send (lose V) (Haar.average μ U M) = Haar.average μ Q (send (lose V) M) := by
  have hi := (central μ h.input M).1
  have ha (X : UG q) : send (keep V) (orbit U M X) = orbit P (send (keep V) M) X :=
    (channels hl (h.split X) M hm).1
  have he (X : UG q) : send (lose V) (orbit U M X) = orbit Q (send (lose V) M) X :=
    (channels hl (h.split X) M hm).2
  unfold Haar.average
  rw [send_integral μ _ _ hi,send_integral μ _ _ hi]
  simp only [ha,he,and_self]

/-- Averaging the input over the full group does not decrease information. -/
theorem jensen (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    {U : Modes q → Matrix I I ℂ} {P : Modes q → Matrix A A ℂ}
    {Q : Modes q → Matrix E E ℂ} (h : Triple V U P Q)
    (M : Matrix I I ℂ) (hm : Density M) :
    info V M ≤ info V (Haar.average μ U M) := by
  have he (X : UG q) : info V (orbit U M X) = info V M :=
    (information hl hn hf (h.split X) M hm).2.2
  have hi := (central μ h.input M).1
  have hmem (X : UG q) : Density (orbit U M X) := (invariant (h.input.unit X) M hm).1
  have hg : Integrable (info V ∘ orbit U M) μ := by
    simp only [Function.comp_def,he]
    exact integrable_const _
  have le := (Input.concave hl hn hf).le_map_integral (info_cont hl hn hf)
    (density_closed I) (ae_of_all _ hmem) hi hg
  simp only [he, integral_const,probReal_univ,one_smul] at le
  exact le

/-- With two uniform averaged outputs, Jensen gives the difference of the logarithms. -/
theorem bound (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    {U : Modes q → Matrix I I ℂ} {P : Modes q → Matrix A A ℂ}
    {Q : Modes q → Matrix E E ℂ} (h : Triple V U P Q)
    (M : Matrix I I ℂ) (hm : Density M)
    (ha : Haar.average μ P (send (keep V) M) = uniform A)
    (he : Haar.average μ Q (send (lose V) M) = uniform E) :
    info V M ≤ Real.log (Fintype.card A) - Real.log (Fintype.card E) := by
  obtain ⟨h1,h2⟩ := images μ hl h M hm
  obtain ⟨h3,h4,_⟩ := mixed hl hn hf M hm
  have hj := jensen μ hl hn hf h M hm
  unfold info at hj
  rw [h1,h2,ha,he,uniform_entropy _ (Transport.size_pos _ h3),
    uniform_entropy _ (Transport.size_pos _ h4)] at hj
  exact hj

end ParticleLoss.HaarBound
