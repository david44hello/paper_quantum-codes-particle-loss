/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Orientation
import Mathlib.Tactic

/-! # Recovering the parameter of a mixed triple -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {x u : F}

theorem zero_iff (h : F) (b : Bool) (x : F) :
    label h (some (b,x)) = none ↔ x = 0 := by
  cases b <;> by_cases hx : x = 0 <;> simp [label, hx] <;> split <;> simp

omit [Fintype F] [DecidableEq F] in
theorem param (ne : h ≠ 1) (hx : x ≠ 0) :
    ∃ u, u ≠ 0 ∧ x = (1-h)*u :=
  ⟨x/(1-h), div_ne_zero hx (sub_ne_zero.mpr ne.symm),
    (mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm)).symm⟩

theorem first (ne : h ≠ 1) (hu : u ≠ 0) :
    label h (some (false,(1-h)*u)) =
      if positive u then some (true,u) else some (false,u^3) := by
  have ha := sub_ne_zero.mpr ne.symm
  simp [label, mul_ne_zero ha hu, mul_div_cancel_left₀ u ha]

omit [DecidableEq F] in
/-- The two possible readings of a second-copy coordinate give
opposite orientations. -/
theorem options (two : (2 : F) ≠ 0) (root : h^3 = 1) (hx : x ≠ 0) :
    ∃ u, positive u ∧ (x = 2*u ∨ x = (-2*h)*u) := by
  have hc := mul_ne_zero (neg_ne_zero.mpr two) (root_ne root)
  by_cases hp : positive (x/2)
  · exact ⟨x/2,hp,Or.inl (mul_div_cancel₀ _ two).symm⟩
  · let u := x / (-2*h)
    have hu : u ≠ 0 := div_ne_zero hx hc
    have he : x = (-2*h)*u := (mul_div_cancel₀ _ hc).symm
    have e : x/2 = -(h*u) := by
      rw [div_eq_iff two]
      linear_combination he
    rw [e, flips two (mul_ne_zero (root_ne root) hu), rotates root, not_not] at hp
    exact ⟨u,hp,Or.inr he⟩

theorem second (two : (2 : F) ≠ 0) (root : h^3 = 1) (hp : positive u)
    (he : x = 2*u ∨ x = (-2*h)*u) :
    label h (some (true,x)) = some (true,u) := by
  have hu := positive_ne hp
  rcases he with rfl | rfl
  · simp [label, mul_ne_zero two hu, mul_div_cancel_left₀ u two, hp]
  · have hc := mul_ne_zero (neg_ne_zero.mpr two) (root_ne root)
    have e : (-2*h)*u/2 = -(h*u) := by rw [div_eq_iff two]; ring
    have hn : ¬ positive ((-2*h)*u/2) := by
      rw [e, flips two (mul_ne_zero (root_ne root) hu), rotates root, not_not]
      exact hp
    simp only [label, ite_eq_right (mul_ne_zero hc hu), ite_eq_right hn, mul_div_cancel_left₀ u hc]

theorem mixed_first (ne : h ≠ 1) (hp : positive u) :
    label h (some (false,x)) = some (true,u) ↔ x = (1-h)*u := by
  constructor
  · intro he
    have hx : x ≠ 0 := fun e => by simp [e, label] at he
    obtain ⟨v,hv,rfl⟩ := param ne hx
    rw [first ne hv] at he
    split at he <;> simp at he
    rw [he]
  · rintro rfl
    rw [first ne (positive_ne hp),ite_eq_left hp]

theorem mixed_second (two : (2 : F) ≠ 0) (root : h^3 = 1) (hp : positive u) :
    label h (some (true,x)) = some (true,u) ↔ x = 2*u ∨ x = (-2*h)*u := by
  refine ⟨fun he => ?_, second two root hp⟩
  have hx : x ≠ 0 := fun e => by simp [e, label] at he
  obtain ⟨v,hv,e⟩ := options two root hx
  rw [second two root hv e] at he
  have : v = u := by simpa using he
  exact this ▸ e

theorem possibilities (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1)
    (p : Point F) : label h p = none ∨
    (∃ u, positive u ∧ label h p = some (true,u)) ∨
    ∃ u, u ≠ 0 ∧ ¬ positive u ∧ label h p = some (false,u^3) := by
  rcases p with _ | ⟨b,x⟩
  · exact Or.inl rfl
  by_cases hx : x = 0
  · exact Or.inl ((zero_iff h b x).mpr hx)
  right
  cases b
  · obtain ⟨v,hv,rfl⟩ := param ne hx
    rw [first ne hv]
    split
    · exact Or.inl ⟨v,by assumption,rfl⟩
    · exact Or.inr ⟨v,hv,by assumption,rfl⟩
  · obtain ⟨v,hv,e⟩ := options two root hx
    exact Or.inl ⟨v,hv,second two root hv e⟩

end ParticleLoss.FieldStarter
