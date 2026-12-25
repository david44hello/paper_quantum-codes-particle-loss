/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Center.Stabilizer
public import ParticleLoss.Boson.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Center
open Finset Boson Directions
variable {q N n : ℕ} {G : Type} [AddCommGroup G]

theorem survivor_shift (h : Geometry G N) (e : Fin q ≃ G) (a : G) (Y : Occ q (N-1)) :
    charge e (shift e a Y) = charge e Y - a := by
  let B := Sym.replicate N (e.symm 0)
  exact (shift_laws_proof h e a B Y).2

@[simp] theorem missing_value (e : Fin q ≃ G) (Y : Occ q n) :
    e (missing e Y) = -charge e Y := e.apply_symm_apply _

theorem centered (h : Geometry G N) (e : Fin q ≃ G) (Y : Occ q (N-1)) :
    charge e (shift e (-(e (missing e Y))) Y) = 0 := by
  rw [survivor_shift h,missing_value,neg_neg,sub_self]

def locate (h : Geometry G N) (e : Fin q ≃ G) (Y : Occ q (N-1)) : Rows e N × Fin q :=
  (⟨shift e (-(e (missing e Y))) Y,centered h e Y⟩,missing e Y)

theorem lost_label (h : Geometry G N) (e : Fin q ≃ G) (Z : Rows e N) (i : Fin q) :
    missing e (label e N (Z,i)) = i := by
  apply e.injective
  change e (missing e (shift e (e i) Z.val)) = e i
  rw [missing_value,survivor_shift h, Z.property,zero_sub,neg_neg]

def coord (h : Geometry G N) (e : Fin q ≃ G) : Rows e N × Fin q ≃ Occ q (N-1) where
  toFun := label e N
  invFun := locate h e
  left_inv := by
    rintro ⟨Z,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change shift e (-(e (missing e (label e N (Z,i))))) (shift e (e i) Z.val) = Z.val
      rw [lost_label h,shift_add,neg_add_cancel,shift_zero]
    · exact lost_label h e Z i
  right_inv := by
    intro Y
    change shift e (e (missing e Y)) (shift e (-(e (missing e Y))) Y) = Y
    rw [shift_add,add_neg_cancel,shift_zero]

theorem survivor_coordinates_proof (h : Geometry G N) (e : Fin q ≃ G) :
    Function.Bijective (label e N) ∧
    ∀ Y : Occ q (N-1), charge e (shift e (-(e (missing e Y))) Y) = 0 ∧
      ∀ i : Fin q, charge e Y + e i = 0 ↔ i = missing e Y := by
  refine ⟨(coord h e).bijective,fun Y => ⟨centered h e Y,?_⟩⟩
  intro i
  constructor
  · intro he
    apply e.injective
    rw [missing_value]
    exact eq_neg_of_add_eq_zero_right he
  · rintro rfl
    rw [missing_value,add_neg_cancel]

theorem multiplicity_proof [DecidableEq G] (h : Geometry G N) (e : Fin q ≃ G) :
    Fintype.card (Rows e N) * q = (q+N-2).choose (N-1) := by
  have eq := Fintype.card_congr (coord h e)
  simpa only [Fintype.card_prod,Fintype.card_fin,sector_card,
    show q+(N-1)-1 = q+N-2 by have := geometry_size h; omega] using eq

end ParticleLoss.Center
