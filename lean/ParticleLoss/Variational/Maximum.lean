/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Variational.Rotate
public import ParticleLoss.Resolvent.Statements
import Mathlib.Tactic

/-! # Attainment of the variational maximum in the original coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Variational
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Resolvent
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem recover_basis (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (hu : Uᴴ * U = 1) (ht : Tᴴ * T = 1) (X : Matrix E A ℂ) :
    inBases U T (T * X * Uᴴ) = X := by
  rw [inBases, Matrix.mul_assoc T X, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul,
    Matrix.mul_assoc, hu, Matrix.mul_one]

theorem integrate_as (R : J → Matrix E A ℂ) (M : Matrix A A ℂ)
    (hm : Density M) (hb : Density (send R M)) :
    integrand R M = total (weights R hm.1.1.eigenvectorUnitary hb.1.1.eigenvectorUnitary)
      hm.1.1.eigenvalues hb.1.1.eigenvalues := by
  funext s
  rw [integrand, dite_eq_left (And.intro hm.1.1 hb.1.1)]

omit [DecidableEq A] [DecidableEq E] in
theorem total_entries (R : J → Matrix E A ℂ) (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (a : A → ℝ) (b : E → ℝ) (s : ℝ) :
    total (weights R U T) a b s =
      ∑ k, ∑ j, ∑ i, Complex.normSq (inBases U T (R k) j i) * kernel (a i) (b j) s := by
  simp only [total, weights, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

/-- Each interior value is the maximum over unrestricted test matrices. -/
theorem maximum (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M)
    (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    (∀ X, trial R X s M ≤ integrand R M s) ∧ (∃ X, trial R X s M = integrand R M s) := by
  have hb := density hf.tp M hm
  let a := hm.1.1.eigenvalues
  let b := hb.1.1.eigenvalues
  let U : Matrix A A ℂ := hm.1.1.eigenvectorUnitary
  let T : Matrix E E ℂ := hb.1.1.eigenvectorUnitary
  let Z := fun k => inBases U T (R k)
  have hw := transition hf M hm hb
  have ha : ∀ i, 0 ≤ a i := (probabilities _ hm).1
  have hB : ∀ j, 0 ≤ b j := (probabilities _ hb).1
  have he (k : J) (j : E) (i : A) (x : ℂ) :=
    Resolvent.square s (a i) (b j) h0 h1 (ha i) (hB j) (Z k j i) x (by
      intro hz
      have hs := Resolvent.support _ _ _ hw ha j i hz
      unfold weights at hs
      rw [Finset.sum_mul] at hs
      exact (sum_eq_zero_iff_of_nonneg
        (fun l _ => mul_nonneg (Complex.normSq_nonneg (Z l j i)) (ha i))).mp hs k (mem_univ k))
  rw [integrate_as R M hm hb, total_entries]
  constructor
  · intro X
    simp only [trial, diagonal_score M (send R M) hm.1.1 hb.1.1]
    refine sum_le_sum fun k _ => sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    apply sub_nonneg.mp
    rw [he k j i (inBases U T (X k) j i)]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h1.le)
      (add_nonneg (mul_nonneg h0.le (ha i)) (mul_nonneg (sub_nonneg.mpr h1.le) (hB j))))
      (Complex.normSq_nonneg _)
  · let Y := fun k => Matrix.of fun j i => optimal s (a i) (b j) (Z k j i)
    refine ⟨fun k => T * Y k * Uᴴ, ?_⟩
    simp only [trial, diagonal_score M (send R M) hm.1.1 hb.1.1]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hr := recover_basis U T hm.1.1.eigenvectorUnitary.2.1 hb.1.1.eigenvectorUnitary.2.1 (Y k)
    rw [hr]
    have ho := he k j i (optimal s (a i) (b j) (Z k j i))
    rw [sub_self, map_zero, mul_zero] at ho
    exact (sub_eq_zero.mp ho).symm

/-- Recovery of the information by integration, including singular matrices. -/
theorem recover (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M) :
    IntervalIntegrable (integrand R M) volume 0 1 ∧
    (∫ s in (0:ℝ)..1, integrand R M s) = d - 1 - coherent R M := by
  have hb := density hf.tp M hm
  obtain ⟨ha,ha1⟩ := probabilities M hm
  obtain ⟨hB,hB1⟩ := probabilities _ hb
  rw [integrate_as R M hm hb, coherent, sum_formula M hm.1.1, sum_formula _ hb.1.1]
  exact ⟨Resolvent.integrable _ _ _ ha hB,
    entropy_integral _ _ _ (transition hf M hm hb) ha hB ha1 hB1⟩

end ParticleLoss.Variational
