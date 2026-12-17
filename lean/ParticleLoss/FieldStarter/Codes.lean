/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Mixed
public import ParticleLoss.Starter.Statements
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # A field construction for three-particle codes -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

theorem differences_proof (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1)
    (b c : Bool) (d : F) (ok : b ≠ c ∨ d ≠ 0) :
    ∃! x, label h (some (b,x)) = label h (some (c,x+d)) := by
  cases b <;> cases c
  · exact first_unique two root ne (ok.resolve_left (by simp))
  · exact cross_unique two root ne d
  · obtain ⟨y,hy,uniq⟩ := cross_unique two root ne (-d)
    refine ⟨y + -d,by simpa only [neg_add_cancel_right] using hy.symm,?_⟩
    intro x hx
    have he : x+d = y := uniq (x+d) (by simpa only [add_neg_cancel_right] using hx.symm)
    rw [← he,add_neg_cancel_right]
  · exact second_unique two root ne (ok.resolve_left (by simp))

theorem valid_proof (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) :
    Valid (label h) := by
  refine ⟨partition_proof two root ne, ?_, differences_proof two root ne⟩
  intro b
  change ∃! x, none = label h (some (b,x))
  exact ⟨0,((zero_iff h b 0).mpr rfl).symm,fun x hx => (zero_iff h b x).mp hx.symm⟩

theorem parameters (res : Fintype.card F % 6 = 1) :
    (2 : F) ≠ 0 ∧ ∃ h : F, h^3 = 1 ∧ h ≠ 1 := by
  constructor
  · have hchar : ringChar F ≠ 2 := by
      intro he
      have := FiniteField.even_card_of_char_two he
      omega
    intro hz
    apply Ring.neg_one_ne_one_of_char_ne_two hchar
    calc
      -(1 : F) = -1 + 2 := by rw [hz,add_zero]
      _ = 1 := by ring
  · have hd : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      omega
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨u,ho⟩ := exists_prime_orderOf_dvd_card 3 hd
    refine ⟨u,?_,?_⟩
    · have he : u^3 = 1 := by rw [← ho, pow_orderOf_eq_one]
      rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
    · intro he
      have : u = 1 := Units.ext he
      simp [this] at ho

theorem codes_proof (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (res : Fintype.card F % 6 = 1) :
    let q := 2 * Fintype.card F + 1
    ∃ h : F, h^3 = 1 ∧ h ≠ 1 ∧
      let D := classes (develop (label h))
      Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
        Attains 3 (cubic (extend D)) ∧ Optimal q 3 (Fintype.card F + 1) := by
  obtain ⟨two,h,root,ne⟩ := parameters res
  exact ⟨h, root, ne, Starter.codes (valid_proof two root ne)⟩

end ParticleLoss.FieldStarter
