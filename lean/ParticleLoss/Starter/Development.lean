/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starter.Model
public import ParticleLoss.Kirkman.Statements
import Mathlib.Tactic

/-! # Unique rows from ordered differences -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Starter
open Finset Families Kirkman
variable {A α : Type} [AddCommGroup A] [Fintype A] [DecidableEq α]

variable {f : Point A → α}

theorem with_infinity (h : Valid f) (b : Bool) (x : A) :
    ∃! k : A, f none = f (some (b,x+k)) := by
  obtain ⟨z,hz,uniq⟩ := h.infinity b
  refine ⟨z-x, by simpa only [add_sub_cancel] using hz,?_⟩
  intro k hk
  exact add_left_cancel (a := x) (by rw [add_sub_cancel]; exact uniq _ hk)

theorem translate_proof (h : Valid f) (p q : Point A) (ne : p ≠ q) :
    ∃! k : A, f (shift k p) = f (shift k q) := by
  rcases p with _ | ⟨b,x⟩ <;> rcases q with _ | ⟨c,y⟩
  · exact (ne rfl).elim
  · exact with_infinity h c y
  · change ∃! k, f (some (b,x+k)) = f none
    simpa only [eq_comm (a := f none)] using with_infinity h b x
  · have ok : b ≠ c ∨ y-x ≠ 0 := by
      by_contra! he
      exact ne (congrArg some (Prod.ext he.1 (sub_eq_zero.mp he.2).symm))
    have eq (k : A) : f (shift k (some (b,x))) = f (shift k (some (c,y))) ↔
        f (some (b,x+k)) = f (some (c,x+k+(y-x))) := by
      rw [show x+k+(y-x) = y+k by abel]
      rfl
    obtain ⟨z,hz,uniq⟩ := h.diff b c (y-x) ok
    refine ⟨z-x,(eq _).mpr (by rwa [add_sub_cancel]),?_⟩
    intro k hk
    apply add_left_cancel (a := x)
    rw [add_sub_cancel]
    exact uniq _ ((eq k).mp hk)

theorem table_proof (h : Valid f) : Table (develop f) := by
  constructor
  · intro j p
    let e := (pointIndex A).trans (shift ((Fintype.equivFin A).symm j))
    rw [← h.size (e p)]
    apply card_equiv e
    intro x
    unfold cell
    rw [mem_filter,mem_filter,and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
    rfl
  · intro p q hn
    let e := (Fintype.equivFin A).symm
    let P := fun k => f (shift k (pointIndex A p)) = f (shift k (pointIndex A q))
    have tr (j) : develop f j p = develop f j q ↔ P (e j) := Iff.rfl
    exact (e.existsUnique_congr tr).mpr (translate_proof h _ _ ((pointIndex A).injective.ne hn))

theorem codes_proof (h : Valid f) :
    let q := 2 * Fintype.card A + 1
    let D := classes (develop f)
    Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 (Fintype.card A + 1) := by
  obtain ⟨d,fd⟩ := certify (table_proof h)
  have hp : 0 < Fintype.card A := Fintype.card_pos
  obtain ⟨_,hr,att,opt⟩ := all_codes (by omega : 3 ≤ 2 * Fintype.card A + 1) d fd
  exact ⟨d,fd,hr,att,by rw [show Fintype.card A + 1 = (2 * Fintype.card A + 1 + 1)/2 by omega]; exact opt⟩

end ParticleLoss.Starter
