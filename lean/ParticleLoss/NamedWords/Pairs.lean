/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NamedWords.Cubic
import Mathlib.Tactic

/-! # The midpoint and the reflected pairs in each round -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NamedWords
open Finset Boson Families
open scoped Classical
variable {q : ℕ}
theorem twice (hq : 2 ≤ q) (he : Even q) :
    Function.Bijective (fun x : ZMod (q-1) => x+x) := by
  have nz : NeZero (q-1) := ⟨by omega⟩
  have odd : Odd (q-1) := by
    obtain ⟨m,hm⟩ := he
    exact ⟨m-1,by omega⟩
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have hu (x : ZMod (q-1)) : x+x = (u : ZMod (q-1)) * x := by
    rw [← two_mul, show (u : ZMod (q-1)) = 2 by simp [u]]
  have surj : Function.Surjective (fun x : ZMod (q-1) => x+x) := by
    intro y
    refine ⟨(↑(u⁻¹) : ZMod (q-1)) * y,?_⟩
    simp only [hu, ← mul_assoc, Units.mul_inv, one_mul]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,rfl⟩

theorem round_pairs_proof (hq : 2 ≤ q) (he : Even q) (f : Fin q ≃ Option (ZMod (q-1)))
    (g : Fin (q-1) ≃ ZMod (q-1)) (r : ZMod (q-1)) (B : Finset (Fin q)) :
    games f g (g.symm (r+r)) B ↔ pairAt f r B := by
  have inj := (twice hq he).1
  constructor
  · rintro ⟨i,j,hne,edgeEq,rfl⟩
    obtain ⟨x,rfl⟩ := f.symm.surjective i
    obtain ⟨y,rfl⟩ := f.symm.surjective j
    simp only [Equiv.apply_symm_apply] at edgeEq
    have ne := fun h => hne (congrArg f.symm h)
    rcases x with _ | x <;> rcases y with _ | y
    · exact (ne rfl).elim
    · obtain rfl : y = r := inj edgeEq
      exact .inl rfl
    · obtain rfl : x = r := inj edgeEq
      exact .inl (pair_comm _ _)
    · change x+y = r+r at edgeEq
      refine .inr ⟨x,?_,?_⟩
      · rintro rfl
        exact ne (congrArg some (add_left_cancel edgeEq).symm)
      · rw [← edgeEq,add_sub_cancel_left]
  · rintro (rfl | ⟨x,hx,rfl⟩)
    · exact ⟨_,_,f.symm.injective.ne (by simp : (none : Option (ZMod (q-1))) ≠ some r),
        by simp [edge],rfl⟩
    · have ne : x ≠ r+r-x := by
        intro eq
        exact hx (inj (show x+x = r+r by calc
          x+x = x+(r+r-x) := congrArg (x+·) eq
          _ = r+r := by abel))
      exact ⟨_,_,f.symm.injective.ne (fun e => ne (Option.some.inj e)),
        by simp [edge],rfl⟩

end ParticleLoss.NamedWords
