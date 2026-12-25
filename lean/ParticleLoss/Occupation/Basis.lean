/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Occupation.Product
public import ParticleLoss.Number.Statements
import Mathlib.Tactic

/-! # Occupation products span in every mode basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Occupation
open Finset Matrix ParticleLoss.Boson ParticleLoss.Number
open scoped ComplexConjugate ComplexOrder
variable {q n : ℕ}

theorem build_from_words (b : Fin q → Sector q 1) (i : Fin q)
    (h : Submodule.span ℂ (Set.range (word b n)) = ⊤)
    (U : Submodule ℂ (Sector q (n+1)))
    (hu : ∀ s : Occ q n, word b (n+1) (Sym.cons i s) ∈ U) :
    LinearMap.range (C (b i) n).mulVecLin ≤ U := by
  apply LinearMap.range_le_iff_comap.mpr
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  have he := hu s
  rw [word_cons] at he
  exact he

theorem creation_range (v : Sector q 1) (n : ℕ) :
    LinearMap.range (number (n+1) (cut q (n+1) 1 n) v).mulVecLin =
    LinearMap.range (C v n).mulVecLin := by
  rw [range_number (Nat.succ_pos _), range_mulVecLin]
  rfl

theorem create_single (v : Sector q 1) (Z : Occ q n) :
    create v (Pi.single Z 1) = (cut q (n+1) 1 n Z)ᴴ *ᵥ v := by
  rw [create, Matrix.mulVec_single_one]
  rfl

theorem word_span (b : Module.Basis (Fin q) ℂ (Sector q 1)) (n : ℕ) :
    Submodule.span ℂ (Set.range (word b n)) = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    intro x _
    have he : x = x 0 • word b 0 0 := by
      funext s
      rw [Subsingleton.elim s 0]
      simp [word]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
  | succ n ih =>
    let U := Submodule.span ℂ (Set.range (word b (n+1)))
    have h (i : Fin q) : LinearMap.range (C (b i) n).mulVecLin ≤ U :=
      build_from_words b i ih U fun s => Submodule.subset_span ⟨Sym.cons i s,rfl⟩
    have hadj (Z : Occ q n) (v : Sector q 1) :
        (cut q (n+1) 1 n Z)ᴴ *ᵥ v ∈ U := by
      rw [← b.sum_repr v, Matrix.mulVec_sum]
      refine U.sum_mem fun i _ => ?_
      rw [Matrix.mulVec_smul, ← create_single]
      exact U.smul_mem _ (h i ⟨Pi.single Z 1,rfl⟩)
    apply top_unique
    intro x _
    have he : (∑ Z, (cut q (n+1) 1 n Z)ᴴ * cut q (n+1) 1 n Z) *ᵥ x = x := by
      rw [cut_tp rfl, one_mulVec]
    rw [← he, Matrix.sum_mulVec]
    refine U.sum_mem fun Z _ => ?_
    rw [← mulVec_mulVec]
    exact hadj _ _

/-- Every mode basis gives a basis of occupation products in each sector.
The basis vectors here may be unnormalized. -/
theorem sector_basis (b : Module.Basis (Fin q) ℂ (Sector q 1)) (n : ℕ) :
    LinearIndependent ℂ (word b n) ∧
    Submodule.span ℂ (Set.range (word b n)) = ⊤ := by
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (word_span b n).ge
    (Module.finrank_pi ℂ).symm, word_span b n⟩

end ParticleLoss.Occupation
