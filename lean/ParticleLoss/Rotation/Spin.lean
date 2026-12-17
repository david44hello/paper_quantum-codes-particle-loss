/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rotation.Model
public import ParticleLoss.Linkage.Statements
public import ParticleLoss.Binary.Statements
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Restricting unitary mode changes to special unitary rotations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rotation
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexConjugate
variable {n m : ℕ} {U : Modes 2}

/-- A unitary two-mode matrix is a scalar phase times a special unitary. -/
theorem remove_phase (h : Uᴴ * U = 1) :
    ∃ (z : ℂ) (S : Modes 2), z * conj z = 1 ∧ SU S ∧ U = z • S := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det (n := 2) (by decide)
  have hd : conj U.det * U.det = 1 := by
    simpa only [det_mul,det_conjTranspose,det_one,starRingEnd_apply] using congrArg Matrix.det h
  have hsq : (z * conj z)^2 = 1 := by rw [mul_pow, ← map_pow, hz, mul_comm, hd]
  have hone : z * conj z = 1 := by
    rw [Complex.mul_conj] at hsq ⊢
    have hr : (Complex.normSq z)^2 = 1 := by exact_mod_cast hsq
    exact_mod_cast (show Complex.normSq z = 1 by nlinarith [Complex.normSq_nonneg z])
  refine ⟨z, conj z • U,hone,⟨?_,?_⟩,?_⟩
  · rw [conjTranspose_smul,← starRingEnd_apply,starRingEnd_self_apply,Matrix.smul_mul,
      Matrix.mul_smul,h,smul_smul,hone,one_smul]
  · rw [det_smul,Fintype.card_fin,← map_pow,hz,hd]
  · rw [smul_smul,hone,one_smul]

/-- A scalar acts on degree n with its nth power. -/
theorem scalar (U : Modes 2) (z : ℂ) (n : ℕ) :
    sym (z • U) n = z^n • sym U n := by
  have he : tensor (z • U) n = z^n • tensor U n := by
    ext Y Z
    simp only [tensor,of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_fin]
  rw [sym,sym,sector,sector,he, Matrix.mul_smul, Matrix.smul_mul]

/-- The spin n/2 representation is irreducible upon restriction to SU(2). -/
theorem irreducible (n : ℕ) : Irreducible n := by
  obtain ⟨hi,hw⟩ := (Linkage.symmetric_irreducible (q := 2) (by decide) n).1
  refine ⟨hi,fun W h => hw W ?_⟩
  intro X hx v hv
  obtain ⟨z,S,_,hs,rfl⟩ := remove_phase hx
  change sym (z • S) n *ᵥ v ∈ W
  rw [scalar,smul_mulVec]
  exact W.smul_mem _ (h S hs v hv)

theorem dimension (n : ℕ) : Module.finrank ℂ (H n) = n+1 := by
  exact (Module.finrank_pi ℂ).trans ((Fintype.card_congr (coord n)).trans (Fintype.card_fin _))

/-- Distinct symmetric degrees have inequivalent spin representations. -/
theorem inequivalent (h : n ≠ m) : ¬Equivalent n m := by
  rintro ⟨F,_⟩
  have e := F.finrank_eq
  rw [dimension,dimension] at e
  omega

end ParticleLoss.Rotation
