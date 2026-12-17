/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiDevelopment.Translation
public import ParticleLoss.Nineteen.Statements
import Mathlib.Tactic

/-! # From row labels to the finite Hanani system -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiDevelopment
open Finset Families Hanani
variable {A C I : Type} [AddCommGroup A] [Fintype A] [Fintype C] [Fintype I]
variable {f : I → Point C A → ℕ} {r : Point C A → ℕ}
theorem resolution_proof (h : Valid f r) :
    Present (2 * (Fintype.card I * Fintype.card A) + 1) := by
  let e : Fin (2 * (Fintype.card I * Fintype.card A) + 1) ≃ Point C A :=
    Fintype.equivOfCardEq (by simp [Point,h.count,mul_assoc])
  let l := (Fintype.equivFin (Label I A)).symm
  let u := fun i x => row f r (l i) (e x)
  refine ⟨_,Nineteen.system u,l.symm none,Nineteen.certify u _ ?_ ?_ ?_ ?_⟩
  · simp only [Label,Fintype.card_option,Fintype.card_prod]
    omega
  · intro i x hx
    rw [← sizes_proof h (l i) (e x) hx]
    apply card_equiv e
    intro y
    simp only [Kirkman.cell,mem_filter,mem_univ,true_and]
    rfl
  · intro x y ne
    have eq (i) : u i x ≠ 0 ∧ u i x = u i y ↔ together (row f r (l i)) (e x) (e y) := Iff.rfl
    exact (l.existsUnique_congr eq).mpr (pairs_proof h _ _ (e.injective.ne ne))
  · intro i hi
    have hne : l i ≠ none := fun he => hi (l.eq_symm_apply.mpr he)
    have eq (x) : u i x = 0 ↔ row f r (l i) (e x) = 0 := Iff.rfl
    exact (e.existsUnique_congr eq).mpr (omission_proof h _ hne)

end ParticleLoss.HananiDevelopment
