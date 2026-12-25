/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Copies.Model
public import ParticleLoss.Bound.Statements
import Mathlib.Tactic

/-! # The kernel common to all logical labels -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Copies
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {I A E : Type} {K : ℕ} [Fintype A] [Fintype E] [DecidableEq E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {U : Matrix E E ℂ} {d : E → ℝ}

omit [DecidableEq E] [Fintype A] in
theorem column (c : E → ℂ) (k : Fin K) (a : A) :
    (∑ e, c e • errors V W e) a k = (Matrix.of (V (W k)) *ᵥ c) a := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, errors, Matrix.of_apply,
    Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq E] in
theorem common_kernel (hc : Common V W G) (k : Fin K) (c : E → ℂ) :
    (Matrix.of G)ᵀ *ᵥ c = 0 ↔ Matrix.of (V (W k)) *ᵥ c = 0 := by
  have h := gram_pair hc k k
  rw [ite_eq_left rfl] at h
  rw [← h, Matrix.conjTranspose_mul_self_mulVec_eq_zero]

omit [DecidableEq E] in
theorem relation (hp : 0 < K) (hc : Common V W G) (c : E → ℂ) :
    (∑ e, c e • errors V W e) = 0 ↔ (Matrix.of G)ᵀ *ᵥ c = 0 := by
  constructor
  · intro h
    rw [common_kernel hc ⟨0,hp⟩]
    funext a
    rw [← column, h]
    rfl
  · intro h
    ext a k
    rw [column, (common_kernel hc k c).mp h]
    rfl

omit [DecidableEq E] in
theorem independent_iff_proof (hp : 0 < K) (hc : Common V W G) :
    LinearIndependent ℂ (errors V W) ↔ (Matrix.of G)ᵀ.PosDef := by
  have ps : (Matrix.of G)ᵀ.PosSemidef := by
    have h := gram_pair hc ⟨0,hp⟩ ⟨0,hp⟩
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [Fintype.linearIndependent_iff, ps.posDef_iff_mulVec_injective]
  constructor
  · intro hi x y h
    apply sub_eq_zero.mp
    have hz : (Matrix.of G)ᵀ *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
    exact funext (hi _ ((relation hp hc _).mpr hz))
  · intro hi c h
    have hz := (relation hp hc c).mp h
    have he : c = 0 := hi (hz.trans (mulVec_zero _).symm)
    exact fun i => congrFun he i

theorem diagonalize_proof (hp : 0 < K) (hc : Common V W G) (hi : LinearIndependent ℂ (errors V W)) :
    ∃ U d, Resolves G U d := by
  have pd := (independent_iff_proof hp hc).mp hi
  refine ⟨pd.1.eigenvectorUnitary, pd.1.eigenvalues, pd.1.eigenvectorUnitary.2,
    pd.eigenvalues_pos, ?_⟩
  have hu := pd.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hu
  exact hu

theorem rotated_proof (hc : Common V W G) (hd : Resolves G U d) (k l : Fin K) :
    (mixed V W U k)ᴴ * mixed V W U l =
      if k = l then diagonal (fun e => (d e : ℂ)) else 0 := by
  unfold mixed
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, gram_pair hc]
  split
  · exact hd.diagonalizes
  · rw [Matrix.mul_zero, Matrix.zero_mul]

end ParticleLoss.Copies
