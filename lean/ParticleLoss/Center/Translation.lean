/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Center.Model
public import ParticleLoss.Directions.Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Center
open Finset Boson Directions
variable {q N n : ℕ} {G : Type} [AddCommGroup G]

theorem geometries_proof (g : ℕ) : Geometry (Space 3 g) 3 ∧ Geometry (Space 2 g) 4 := by
  exact ⟨Or.inl ⟨rfl,triple_add⟩,Or.inr ⟨rfl,binary_add⟩⟩

theorem geometry_size (h : Geometry G N) : 2 ≤ N := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem degree_zero (h : Geometry G N) (a : G) : N • a = 0 := by
  rcases h with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · rw [show (3:ℕ) = 2+1 by rfl, succ_nsmul, two_nsmul, hs, neg_add_cancel]
  · rw [show (4:ℕ) = 2+2 by rfl, add_nsmul, two_nsmul, hs]

@[simp] theorem move_value (e : Fin q ≃ G) (a : G) (i : Fin q) :
    e (move e a i) = e i + a := e.apply_symm_apply _

theorem move_inj (e : Fin q ≃ G) (a : G) : Function.Injective (move e a) :=
  fun _ _ he => e.injective (add_right_cancel (e.symm.injective he))

@[simp] theorem move_diff (e : Fin q ≃ G) (i j : Fin q) :
    move e (e j - e i) i = j := by
  apply e.injective
  rw [move_value]
  abel

@[simp] theorem shift_zero (e : Fin q ≃ G) (B : Occ q n) : shift e 0 B = B := by
  have eq : move e 0 = id := by funext i; simp [move]
  rw [shift, eq, Sym.map_id]

theorem shift_add (e : Fin q ≃ G) (a b : G) (B : Occ q n) :
    shift e a (shift e b B) = shift e (a+b) B := by
  rw [shift,shift,Sym.map_map,shift]
  apply Sym.map_congr
  intro i _
  apply e.injective
  rw [Function.comp_apply,move_value,move_value,move_value]
  abel

theorem charge_shift (e : Fin q ≃ G) (a : G) (B : Occ q n) :
    charge e (shift e a B) = charge e B + n • a := by
  have em : e ∘ move e a = fun i => e i + a := by funext i; exact move_value _ _ _
  unfold charge shift
  have const (L : Multiset (Fin q)) : (L.map (fun _ => a)).sum = L.card • a := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons i L ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.card_cons,
        succ_nsmul,add_comm]
  rw [Sym.coe_map,Multiset.map_map,em,Multiset.sum_map_add,const,Sym.card_coe]

theorem shift_laws_proof (h : Geometry G N) (e : Fin q ≃ G) (a : G)
    (B : Occ q N) (Y : Occ q (N-1)) :
    charge e (shift e a B) = charge e B ∧
    charge e (shift e a Y) = charge e Y - a := by
  have ha := degree_zero h a
  have hs : (N-1) • a = -a := by
    have hn := geometry_size h
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel (show 1 ≤ N by omega),ha]
  rw [charge_shift, charge_shift, ha, hs,add_zero, sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

end ParticleLoss.Center
