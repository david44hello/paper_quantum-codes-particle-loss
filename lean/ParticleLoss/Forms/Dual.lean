/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Forms.Differentiation
import Mathlib.Tactic

/-! # The dual representation has no proper nonzero invariant subspace

From a vector nonzero in one coordinate, subtract scalar multiples from
phase transforms to kill every other coordinate while keeping that one.
Translations make every coordinate available.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Forms
open Finset Boson Center Invariant
open scoped ComplexConjugate
variable {q N : ℕ} {G : Type} [AddCommGroup G]

theorem distinguish (e : Fin q ≃ G) (i j : Fin q) (hne : i ≠ j) :
    ∃ χ : AddChar G ℂ, χ (-(e i)) ≠ χ (-(e j)) := by
  by_contra! he
  exact one_ne_zero ((phase_test e (-(e i)) (-(e j)) 1).mp (fun χ => by rw [he χ])
    (fun h => hne (e.injective (neg_injective h))))

variable {e : Fin q ≃ G} {S : Submodule ℂ (Fin q → ℂ)}

theorem shift_to (hs : Stable e S) (hne : S ≠ ⊥) (i : Fin q) :
    ∃ x ∈ S, x i ≠ 0 := by
  obtain ⟨x,hx,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine ⟨_,hs.1 (e i - e j) x hx,?_⟩
  rw [neg_sub,move_diff]
  exact hj

theorem isolate (hs : Stable e S) (hne : S ≠ ⊥) (i : Fin q) (T : Finset (Fin q)) :
    ∃ x ∈ S, x i ≠ 0 ∧ ∀ j ∈ T, i ≠ j → x j = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,h⟩ := shift_to hs hne i
    exact ⟨x,hx,h,by simp⟩
  | @insert j T _ ih =>
    obtain ⟨x,hx,hi,hz⟩ := ih
    by_cases h : i = j
    · subst j
      refine ⟨x,hx,hi,fun l hl he => hz l ?_ he⟩
      exact (mem_insert.mp hl).resolve_left he.symm
    obtain ⟨χ,hd⟩ := distinguish e i j h
    refine ⟨_,S.sub_mem (hs.2 χ x hx) (S.smul_mem (χ (-(e j))) hx),?_,?_⟩
    · change χ (-(e i)) * x i - χ (-(e j)) * x i ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hd) hi
    · intro l hl he
      change χ (-(e l)) * x l - χ (-(e j)) * x l = 0
      rcases mem_insert.mp hl with rfl | ht
      · exact sub_self _
      · rw [hz l ht he,mul_zero,mul_zero,sub_self]

/-- The dual action has no proper nonzero complex invariant subspace. -/
theorem irreducible_proof (e : Fin q ≃ G) (S : Submodule ℂ (Fin q → ℂ)) (hs : Stable e S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  right
  apply top_unique
  intro v _
  have one (i : Fin q) : (fun j => if i = j then v i else 0) ∈ S := by
    obtain ⟨x,hx,hi,hz⟩ := isolate hs h i univ
    have he : (fun j => if i = j then v i else 0) = (v i / x i) • x := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases he : i = j
      · subst j
        rw [ite_eq_left rfl,div_mul_cancel₀ _ hi]
      · rw [ite_eq_right he,hz j (mem_univ _) he,mul_zero]
    rw [he]
    exact S.smul_mem _ hx
  have eq : v = ∑ i, (fun j => if i = j then v i else 0) := by
    funext j
    simp [Finset.sum_apply]
  rw [eq]
  exact S.sum_mem fun i _ => one i

end ParticleLoss.Forms
