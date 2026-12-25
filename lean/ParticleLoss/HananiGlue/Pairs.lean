/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiGlue.Rows
import Mathlib.Tactic

/-! # Local and crossing pair occurrences -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiGlue
open Finset Hanani KirkmanGlue Starter GroupDesign HananiFrame HananiLocal
variable {X G I : Type} [Fintype X] [DecidableEq G]
variable {g : X → G} {F : Rows X} {A : G → Classes X}
theorem unique_group {x y : Point X} (hne : x ≠ y) {a d : G}
    (hx : within (fiber g a) x) (hy : within (fiber g a) y)
    (hx' : within (fiber g d) x) (hy' : within (fiber g d) y) : a = d := by
  rcases x with _ | ⟨b,i⟩
  · rcases y with _ | ⟨c,j⟩
    · exact (hne rfl).elim
    · exact ((in_group _ _ _).mp hy).symm.trans ((in_group _ _ _).mp hy')
  · exact ((in_group _ _ _).mp hx).symm.trans ((in_group _ _ _).mp hx')

theorem inside (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a))
    {x y : Point X} (hne : x ≠ y) {a : G}
    (hx : within (fiber g a) x) (hy : within (fiber g a) y) :
    ∃! p : Option X × Finset (Point X), combine F A p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2 := by
  obtain ⟨p,⟨hp,h₁,h₂⟩,hu⟩ := (ha a).pair x y hx hy hne
  refine ⟨p,⟨.inl ⟨a,hp⟩,h₁,h₂⟩,?_⟩
  rintro q ⟨⟨d,hq⟩ | ⟨i,_,hq⟩,h₃,h₄⟩
  · have hs := ((ha d).support _ _ hq).2
    obtain rfl := unique_group hne hx hy (hs x h₃) (hs y h₄)
    exact hu q ⟨hq,h₃,h₄⟩
  · rcases x with _ | ⟨b,j⟩
    · exact (show False from hf.support _ _ hq _ h₃).elim
    rcases y with _ | ⟨c,k⟩
    · exact (show False from hf.support _ _ hq _ h₄).elim
    have eq := ((in_group _ _ _).mp hx).trans ((in_group _ _ _).mp hy).symm
    exact (hne (congrArg some (hf.distinct _ _ hq b c j k h₃ h₄ eq))).elim

theorem between (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a))
    (b c : Bool) (j k : X) (hne : g j ≠ g k) :
    ∃! p : Option X × Finset (Point X),
      combine F A p.1 p.2 ∧ some (b,j) ∈ p.2 ∧ some (c,k) ∈ p.2 := by
  obtain ⟨p,⟨hp,h₁,h₂⟩,hu⟩ := hf.cross b c j k hne
  refine ⟨(some p.1,p.2),⟨.inr ⟨p.1,rfl,hp⟩,h₁,h₂⟩,?_⟩
  rintro ⟨l,B⟩ ⟨⟨a,hb⟩ | ⟨i,hi,hb⟩,h₃,h₄⟩
  · have hs := ((ha a).support _ _ hb).2
    exact (hne (((in_group _ _ _).mp (hs _ h₃)).trans
      ((in_group _ _ _).mp (hs _ h₄)).symm)).elim
  · change l = some i at hi
    subst l
    exact congrArg (fun q : X × Finset (Point X) => (some q.1,q.2)) (hu (i,B) ⟨hb,h₃,h₄⟩)

theorem pairs_proof (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) (x y : Point X)
    (hne : x ≠ y) :
    ∃! p : Option X × Finset (Point X), combine F A p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2 := by
  rcases x with _ | ⟨b,j⟩ <;> rcases y with _ | ⟨c,k⟩
  · exact (hne rfl).elim
  · exact inside hf ha hne (a := g k) trivial ((in_group _ _ _).mpr rfl)
  · exact inside hf ha hne (a := g j) ((in_group _ _ _).mpr rfl) trivial
  · by_cases he : g j = g k
    · exact inside hf ha hne (a := g k) ((in_group _ _ _).mpr he) ((in_group _ _ _).mpr rfl)
    · exact between hf ha b c j k he

end ParticleLoss.HananiGlue
