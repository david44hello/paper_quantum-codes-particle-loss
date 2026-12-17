/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Haar.Group
import Mathlib.Tactic

/-! # Left invariance gives scalar occupation averages -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Haar
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
variable {D : Modes q → Matrix A A ℂ}

theorem orbit_cont (h : Action D) (M : Matrix A A ℂ) : Continuous (orbit D M) :=
  (h.cont.matrix_mul continuous_const).matrix_mul h.cont.matrix_conjTranspose

theorem orbit_mul (h : Action D) (M : Matrix A A ℂ) (X U : UG q) :
    orbit D M (X*U) = act (D X.val) (orbit D M U) := by
  simp only [orbit, act, h.mul, conjTranspose_mul, Matrix.mul_assoc]

/-- The Haar mean preserves trace and commutes with every mode action. -/
theorem central (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (h : Action D) (M : Matrix A A ℂ) :
    Integrable (orbit D M) μ ∧ trace (average μ D M) = trace M ∧
    Commutes D (average μ D M) := by
  letI := compact q
  have hi : Integrable (orbit D M) μ :=
    (orbit_cont h M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, ?_, ?_⟩
  · let L : Matrix A A ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (traceLinearMap A ℝ ℂ)
    have ht (X : UG q) : L (orbit D M X) = trace M := by
      change trace (D X.val * M * (D X.val)ᴴ) = _
      rw [trace_mul_cycle,h.unit,Matrix.one_mul]
    change L (∫ X, orbit D M X ∂μ) = _
    rw [← L.integral_comp_comm hi]
    simp only [ht, integral_const,probReal_univ,one_smul]
  · intro X hx
    let g : UG q := ⟨X,hx,mul_eq_one_comm.mp hx⟩
    have hk : Integrable (fun U => D X * orbit D M U) μ :=
      (continuous_const.matrix_mul (orbit_cont h M)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq := integral_mul_left_eq_self (μ := μ) (orbit D M) g
    simp only [orbit_mul h M g,act] at heq
    change (∫ U, D X * orbit D M U * (D X)ᴴ ∂μ) = Haar.average μ D M at heq
    rw [integral_mul_const_of_integrable hk, integral_const_mul_of_integrable hi] at heq
    have hv : (D X)ᴴ * D X = 1 := h.unit g
    change D X * Haar.average μ D M * (D X)ᴴ = _ at heq
    exact (by
      have e := congrArg (fun B => B * D X) heq
      rw [Matrix.mul_assoc _ (D X)ᴴ, hv, Matrix.mul_one] at e
      exact e)

/-- The full U(q) average of a symmetric-sector state. -/
theorem boson (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hq : 1 ≤ q) (M : Matrix (Boson.Occ q n) (Boson.Occ q n) ℂ) (hm : Density M) :
    average μ (fun X => sym X n) M = uniform (Boson.Occ q n) := by
  obtain ⟨_,ht,hc⟩ := central μ (actions q n).1 M
  exact (Linkage.symmetric_irreducible hq n).2 _ hc (ht.trans hm.2)

/-- The full U(q) average of an exterior-sector state. -/
theorem fermion (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hn : n ≤ q) (M : Matrix (Nested.Sector q n) (Nested.Sector q n) ℂ) (hm : Density M) :
    average μ (fun X => extPower X n) M = uniform (Nested.Sector q n) := by
  obtain ⟨_,ht,hc⟩ := central μ (actions q n).2 M
  exact (Linkage.exterior_irreducible hn).2 _ hc (ht.trans hm.2)

end ParticleLoss.Haar
