/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Edges
import Mathlib.Tactic

/-! # The two orientations around a first-copy orbit -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {d u x : F}

theorem step_equal (root : h^3 = 1) (ne : h ≠ 1) (hu : u ≠ 0) (hp : ¬ positive u) :
    label h (some (false,(1-h)*u)) = label h (some (false,(1-h)*(h*u))) := by
  rw [first ne hu, first ne (mul_ne_zero (root_ne root) hu), ite_eq_right hp,
    ite_eq_right (mt (rotates root u).mp hp), mul_pow, root, one_mul]

theorem first_pairs (root : h^3 = 1) (ne : h ≠ 1) (hd : d ≠ 0) (x : F) :
    label h (some (false,x)) = label h (some (false,x+d)) ↔
      ∃ u, (u ≠ 0 ∧ ¬ positive u) ∧
        ((x = (1-h)*u ∧ x+d = (1-h)*(h*u)) ∨
         (x = (1-h)*(h*u) ∧ x+d = (1-h)*u)) := by
  constructor
  · intro eq
    obtain ⟨v,hv,rfl⟩ := param ne (nonzero_origin h false false hd eq)
    have diff : (1-h)*v+d ≠ (1-h)*v := by simpa using hd
    have hp : ¬ positive v := by
      intro hpos
      apply diff
      apply (mixed_first ne hpos).mp
      exact eq.symm.trans ((mixed_first ne hpos).mpr rfl)
    have hb := eq.symm.trans ((first ne hv).trans (ite_eq_right hp))
    rcases (first_orbit root ne hv hp).mp hb with he | he | he
    · exact (diff he).elim
    · exact ⟨v,⟨hv,hp⟩,Or.inl ⟨rfl,he⟩⟩
    · have hrot : h^2*v ≠ 0 := mul_ne_zero (pow_ne_zero 2 (root_ne root)) hv
      have hn : ¬ positive (h^2*v) := by rw [sq,mul_assoc,rotates root,rotates root]; exact hp
      have hback : h*(h^2*v) = v := by rw [← mul_assoc, ← pow_succ', root, one_mul]
      exact ⟨h^2*v,⟨hrot,hn⟩,Or.inr ⟨by rw [hback],he⟩⟩
  · rintro ⟨u,⟨hu,hp⟩,⟨hx,hy⟩ | ⟨hx,hy⟩⟩
    · rw [hy,hx]
      exact step_equal root ne hu hp
    · rw [hy,hx]
      exact (step_equal root ne hu hp).symm

theorem first_unique (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (hd : d ≠ 0) :
    ∃! x, label h (some (false,x)) = label h (some (false,x+d)) := by
  have hk := mul_ne_zero (sub_ne_zero.mpr ne.symm) (sub_ne_zero.mpr ne)
  exact signed_origin hd hk (fun u => u ≠ 0 ∧ ¬ positive u)
    (fun u hu => by simp [hu, flips two hu])
    (fun u => (1-h)*u) (fun u => (1-h)*(h*u)) (fun u => (1-h)*(h*u)) (fun u => (1-h)*u)
    (fun u => by ring) (fun u => by ring) _ (first_pairs root ne hd)

end ParticleLoss.FieldStarter
