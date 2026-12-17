/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Schur.Model
public import ParticleLoss.SectorAction.Statements
import Mathlib.Tactic

/-! # Isolating a coordinate by diagonal operators -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Schur
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

def ClosedUnder (D : Modes q → Matrix I I ℂ) (W : Submodule ℂ (I → ℂ)) :=
  ∀ X : Modes q, Xᴴ * X = 1 → ∀ v ∈ W, D X *ᵥ v ∈ W

theorem isolate (hs : Separates D) {W : Submodule ℂ (I → ℂ)} (hw : ClosedUnder D W)
    {v : I → ℂ} (hv : v ∈ W) (i : I) (hi : v i ≠ 0) : Pi.single i (1 : ℂ) ∈ W := by
  have aux (S : Finset I) : ∃ w ∈ W, w i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → w j = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v,hv,hi,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨w,h,hne,hS⟩ := ih
      by_cases eji : j = i
      · subst j
        exact ⟨w,h,hne,fun k hk e => hS k ((mem_insert.mp hk).resolve_left e) e⟩
      obtain ⟨X,z,hx,he,hz⟩ := hs i j (Ne.symm eji)
      have hh : diagonal z *ᵥ w ∈ W := he ▸ hw X hx w h
      let u := diagonal z *ᵥ w - z j • w
      have hu (k : I) : u k = (z k - z j) * w k := by
        simp [u,mulVec,dotProduct,diagonal,ite_mul,sub_mul]
      refine ⟨u,W.sub_mem hh (W.smul_mem _ h), ?_,?_⟩
      · rw [hu]
        exact mul_ne_zero (sub_ne_zero.mpr hz) hne
      · intro k hk e
        rw [hu]
        rcases mem_insert.mp hk with rfl|mem
        · rw [sub_self,zero_mul]
        · rw [hS k mem e,mul_zero]
  obtain ⟨w,h,hn,hs'⟩ := aux univ
  have he : (w i)⁻¹ • w = Pi.single i (1 : ℂ) := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases e : j = i
    · subst j; exact (inv_mul_cancel₀ hn).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right e, hs' j (mem_univ _) e, mul_zero]
  exact he ▸ W.smul_mem _ h

/-- Phase separation and linkage suffice for irreducibility. -/
theorem simple (hi : Nonempty I) (hs : Separates D) (hl : Linked D) : Simple D := by
  refine ⟨hi,fun W hw => ?_⟩
  by_cases hz : W = ⊥
  · exact Or.inl hz
  obtain ⟨v,hv,hne⟩ := W.ne_bot_iff.mp hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hi' := isolate hs hw hv i hi
  refine Or.inr ((Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ I)).mpr fun j => ?_)
  rw [Pi.basisFun_apply]
  obtain ⟨k,X,Y,hx,hy,hki,hjk⟩ := hl i j
  have hk := isolate hs hw (hw X hx _ hi') k (by rw [mulVec_single_one]; exact hki)
  exact isolate hs hw (hw Y hy _ hk) j (by rw [mulVec_single_one]; exact hjk)

/-- A matrix commuting with this family must be scalar. -/
theorem scalar (hi : Nonempty I) (hs : Separates D) (hl : Linked D)
    (M : Matrix I I ℂ) (hm : Commutes D M) : ∃ c : ℂ, M = c • 1 := by
  have hdiag : M = diagonal (fun i => M i i) := by
    ext i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]
    obtain ⟨X,z,hx,he,hz⟩ := hs i j h
    have a := congrArg (fun B : Matrix I I ℂ => B i j) (hm X hx)
    rw [he,diagonal_mul,mul_diagonal,mul_comm (M i j)] at a
    rw [diagonal_apply_ne _ h]
    exact Classical.byContradiction fun hn => hz (mul_right_cancel₀ hn a)
  have link (i j : I) (X : Modes q) (hx : Xᴴ * X = 1) (h : D X j i ≠ 0) :
      M i i = M j j := by
    have eq := hm X hx
    rw [hdiag] at eq
    have a := congrArg (fun B : Matrix I I ℂ => B j i) eq
    rw [mul_diagonal,diagonal_mul,mul_comm (M j j)] at a
    exact mul_left_cancel₀ h a
  obtain ⟨i⟩ := hi
  have hd (j : I) : M j j = M i i := by
    obtain ⟨k,X,Y,hx,hy,hxk,hyi⟩ := hl j i
    exact (link j k X hx hxk).trans (link k i Y hy hyi)
  refine ⟨M i i,hdiag.trans ?_⟩
  ext j k
  by_cases e : j = k <;> simp [e,hd]

/-- A normalized commuting matrix is uniform. -/
theorem uniform_of_commutes (hi : Nonempty I) (hs : Separates D) (hl : Linked D)
    (M : Matrix I I ℂ) (hm : Commutes D M) (ht : trace M = 1) : M = uniform I := by
  obtain ⟨c,rfl⟩ := scalar hi hs hl M hm
  rw [trace_smul,trace_one,smul_eq_mul] at ht
  rw [eq_inv_of_mul_eq_one_left ht, uniform]

end ParticleLoss.Schur
