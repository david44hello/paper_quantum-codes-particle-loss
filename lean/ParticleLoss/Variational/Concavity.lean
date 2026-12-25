/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Variational.Maximum
import Mathlib.Tactic

/-! # Concavity by integration of variational maxima -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Variational
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Resolvent
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem density_convex (A : Type) [Fintype A] : Convex ℝ {M : Matrix A A ℂ | Density M} := by
  intro M hm N hn p t hp ht hpt
  change Density M at hm
  change Density N at hn
  refine ⟨(hm.1.smul hp).add (hn.1.smul ht),?_⟩
  rw [trace_add,trace_smul,trace_smul,hm.2,hn.2,← add_smul,hpt,one_smul]

/-- Convexity of the variational maximum on density matrices. -/
theorem convex (hf : Further V R d) (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    ConvexOn ℝ {M : Matrix A A ℂ | Density M} (fun M => integrand R M s) := by
  refine ⟨density_convex _,?_⟩
  intro M hm N hn p t hp ht hpt
  have h := density_convex A hm hn hp ht hpt
  obtain ⟨X,hX⟩ := (maximum hf _ h s h0 h1).2
  change integrand R (p • M + t • N) s ≤ p * integrand R M s + t * integrand R N s
  rw [← hX, linear]
  exact add_le_add (mul_le_mul_of_nonneg_left ((maximum hf M hm s h0 h1).1 X) hp)
    (mul_le_mul_of_nonneg_left ((maximum hf N hn s h0 h1).1 X) ht)

/-- Concavity of coherent information on the survivor states. -/
theorem concave (hf : Further V R d) :
    ConcaveOn ℝ {M : Matrix A A ℂ | Density M} (coherent R) := by
  refine ⟨density_convex _,?_⟩
  intro M hm N hn p t hp ht hpt
  have h := density_convex A hm hn hp ht hpt
  obtain ⟨hi,ei⟩ := recover hf M hm
  obtain ⟨hj,ej⟩ := recover hf N hn
  obtain ⟨hk,ek⟩ := recover hf _ h
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hk
    ((hi.const_mul p).add (hj.const_mul t)) (fun s hs =>
      (Variational.convex hf s hs.1 hs.2).2 hm hn hp ht hpt)
  rw [ek, intervalIntegral.integral_add (hi.const_mul p) (hj.const_mul t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ei, ej] at hl
  simp only [smul_eq_mul]
  linarith only [hl, congrArg (fun z : ℝ => z * (d-1)) hpt]

/-- Finite mixtures under the same further trace. -/
theorem mixtures (hf : Further V R d) {L : Type} [Fintype L] (p : L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (M : L → Matrix A A ℂ) (hm : ∀ i, Density (M i)) :
    (∑ i, p i * coherent R (M i)) ≤ coherent R (∑ i, p i • M i) := by
  exact (concave hf).le_map_sum (p := M) (w := p) (fun i _ => hp i) hp1 (fun i _ => hm i)

end ParticleLoss.Variational
