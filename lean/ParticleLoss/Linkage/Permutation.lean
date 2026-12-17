/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Linkage.Model
public import ParticleLoss.Schur.Statements
public import ParticleLoss.HardCore.Statements
import Mathlib.Tactic

/-! # Relabeling an exterior occupation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Linkage
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

theorem labels_onto (B : Sector q n) : ∃ Y : Distinct q n, labels Y = B := by
  obtain ⟨Y,he⟩ := enumerate (n := n) B.val.toList (by simp [B.property])
  have h : (List.ofFn Y).Nodup := he.symm ▸ Finset.nodup_toList _
  refine ⟨⟨Y,h⟩,Subtype.ext ?_⟩
  change (List.ofFn Y).toFinset = B.val
  rw [he,Finset.toList_toFinset]

theorem renamed (σ : Equiv.Perm (Fin q)) (Y : Distinct q n) :
    ∃ Z : Distinct q n, Z.val = σ ∘ Y.val ∧ labels Z = HardCore.rename σ (labels Y) := by
  have hz := List.nodup_ofFn.mpr (σ.injective.comp (List.nodup_ofFn.mp Y.property))
  refine ⟨⟨_,hz⟩,rfl,Subtype.ext ?_⟩
  change (List.ofFn (σ ∘ Y.val)).toFinset = (List.ofFn Y.val).toFinset.map σ.toEmbedding
  rw [← List.map_ofFn]
  ext i
  simp only [List.mem_toFinset, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]

theorem perm_tensor (σ : Equiv.Perm (Fin q)) (v : Tuple q n → ℂ) (Y : Tuple q n) :
    (tensor (perm σ) n *ᵥ v) Y = v (σ ∘ Y) := by
  simp only [mulVec,dotProduct,tensor,perm,of_apply,Fintype.prod_ite_zero,prod_const_one]
  have he (Z : Tuple q n) : (∀ i, Z i = σ (Y i)) ↔ Z = σ ∘ Y := funext_iff.symm
  simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

/-- A permutation produces a signed coefficient at the relabeled subset. -/
theorem perm_entry (σ : Equiv.Perm (Fin q)) (B : Sector q n) :
    (perm σ)ᴴ * perm σ = 1 ∧
    extPower (perm σ) n B (HardCore.rename σ B) ≠ 0 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply,← Equiv.sum_comp σ.symm]
    simp [perm, ← starRingEnd_apply, apply_ite (starRingEnd ℂ), ite_mul, Matrix.one_apply,
      eq_comm]
  obtain ⟨Y,rfl⟩ := labels_onto B
  obtain ⟨Z,hz,he⟩ := renamed σ Y
  let v : Sector q n → ℂ := Pi.single (labels Z) 1
  have hi : Raw.Isometry (squareFree (q := q) (N := n) true) n := Raw.square_isometry_proof true
  have hr := restriction _ (sq_coords true q n) hi (exterior_stable (perm σ) n)
  unfold Realizes at hr
  have h := congrArg (fun B => (B *ᵥ v) Y.val) hr
  simp only [← mulVec_mulVec,perm_tensor,← hz,embedded _ (sq_coords true q n)] at h
  rw [alt_at _ Y,alt_at _ Z] at h
  have hn : SectorAction.coeff Z ≠ 0 := by
    simp [SectorAction.coeff,scale,orient, Nat.factorial_ne_zero]
  have heq : (sector (squareFree (q := q) (N := n) true) n (perm σ) *ᵥ v) (labels Y) =
      extPower (perm σ) n (labels Y) (HardCore.rename σ (labels Y)) := by
    rw [← he, show v = Pi.single (labels Z) 1 from rfl,mulVec_single_one]; rfl
  rw [heq, show v (labels Z) = 1 from Pi.single_eq_same _ _,mul_one] at h
  exact right_ne_zero_of_mul (h.symm ▸ hn)

end ParticleLoss.Linkage
