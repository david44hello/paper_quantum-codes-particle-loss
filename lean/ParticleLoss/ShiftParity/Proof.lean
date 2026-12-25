/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ShiftParity.Model
import Mathlib.Tactic

/-! # Choosing the missing coordinate and the opposite endpoint -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ShiftParity
open Finset ParticleLoss.Tripling
variable {X : Type} [AddCommGroup X] {n : ℕ}

/-- Equal sums suffice for the simultaneous translation of all three coordinates. -/
theorem translate (a b : Fin 3 → X) (h : total a = total b) :
    ∃ t : X × X, ∀ i, a i + shift t i = b i := by
  refine ⟨(b 0 - a 0,b 1 - a 1),?_⟩
  intro i
  fin_cases i
  · exact add_sub_cancel _ _
  · exact add_sub_cancel _ _
  · change a 2 + -(b 0 - a 0 + (b 1 - a 1)) = b 2
    calc
      _ = total a - (b 0+b 1) := by unfold total; abel
      _ = b 2 := by rw [h,total,add_comm (b 0+b 1),add_sub_cancel_right]

/-- Any two distinct shifts may be prescribed. -/
theorem prescribe (i j : Fin 3) (hne : i ≠ j) (x y : X) :
    ∃ t : X × X, shift t i = x ∧ shift t j = y := by
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  · exact ⟨(x,y),rfl,rfl⟩
  · exact ⟨(x,-(x+y)),rfl,show -(x + -(x+y)) = y by abel⟩
  · exact ⟨(y,x),rfl,rfl⟩
  · exact ⟨(-(x+y),x),rfl,show -(-(x+y) + x) = y by abel⟩
  · exact ⟨(y,-(x+y)),show -(y + -(x+y)) = x by abel,rfl⟩
  · exact ⟨(-(x+y),y),show -(-(x+y) + y) = x by abel,rfl⟩

/-- The even group size makes parity additive. -/
theorem parity_add {n : ℕ} (x y : Position n) : parity (x+y) = parity x + parity y := by
  have hd : 2 ∣ width n := ⟨6*n+4,by unfold width; omega⟩
  apply Fin.ext
  simp only [parity,Fin.val_add,Nat.mod_mod_of_dvd _ hd]
  exact Nat.add_mod _ _ _

/-- At a fixed group the two neighbors get opposite lists. -/
theorem split_lists {n : ℕ} (t : FullRow n) (i : Fin 3) :
    side t i (i+1) ≠ side t i (i+2) := by
  have h : i+2 ≠ i+1 := by exact fun he => absurd (add_left_cancel he) (by decide)
  simp [side,h]

theorem order_three (i j k : Fin 3) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (t : X × X) : shift t i + shift t j + shift t k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (h rfl).elim | exact (hi rfl).elim | exact (hj rfl).elim |
      simp [shift]
  all_goals abel

theorem all_parities (i j : Fin 3) (h : i ≠ j) {s t : FullRow n}
    (hi : parity (shift s i) = parity (shift t i))
    (hj : parity (shift s j) = parity (shift t j)) (k : Fin 3) :
    parity (shift s k) = parity (shift t k) := by
  by_cases hki : k = i
  · exact hki.symm ▸ hi
  by_cases hkj : k = j
  · exact hkj.symm ▸ hj
  have eq := congrArg (parity (n := n))
    ((order_three i j k h hki hkj s).trans (order_three i j k h hki hkj t).symm)
  simp only [parity_add,hi,hj,add_right_inj] at eq
  exact eq

theorem both {B : Finset (Position n)} (h : Opposite B) (y : Position n) (p : Fin 2) :
    ∃ b ∈ B, parity (y-b) = p := by
  obtain ⟨a,ha,b,hb,ne⟩ := h
  have hne : parity (y-a) ≠ parity (y-b) := by
    intro he
    have hh := congrArg (parity (n := n)) ((sub_add_cancel y a).trans (sub_add_cancel y b).symm)
    rw [parity_add,parity_add,he] at hh
    exact ne (add_left_cancel hh)
  have hc : ∀ a b c : Fin 2, a ≠ b → a = c ∨ b = c := by decide
  exact ((hc _ _ p hne).elim (fun e => ⟨a,ha,e⟩) (fun e => ⟨b,hb,e⟩))

theorem any_parity (n : ℕ) (p : Fin 2) : ∃ z : Position n, parity z = p := by
  have h : p.val < width n := by unfold width; omega
  exact ⟨⟨p.val,h⟩,Fin.ext (Nat.mod_eq_of_lt p.isLt)⟩

/-- Fixing the repeated group's shift and its required edge list still
allows any singleton to be hit by the other group's selected odd edge. -/
theorem reach {n : ℕ} (i j : Fin 3) (hne : i ≠ j) (x y : Position n)
    (u : Fin 2) (B : Fin 2 → Finset (Position n)) (hB : ∀ v, Opposite (B v)) :
    ∃ t : FullRow n, shift t i = x ∧ side t i j = u ∧
      ∃ b ∈ B (side t j i), b + shift t j = y := by
  obtain ⟨z,hz⟩ := any_parity n (if j = i+1 then u else u-1)
  have hnext : i ≠ i+1 := by exact (show ∀ a : Fin 3, a ≠ a+1 by decide) i
  obtain ⟨s,hs,hs'⟩ := prescribe i (i+1) hnext x z
  have hside : side s i j = u := by
    unfold side
    rw [hs',hz]
    split <;> simp_all only [↓reduceIte,sub_add_cancel]
  obtain ⟨b,hb,hp⟩ := both (hB (side s j i)) y (parity (shift s j))
  obtain ⟨t,ht,ht'⟩ := prescribe i j hne x (y-b)
  have ep := all_parities i j hne (s := t) (t := s)
    (by rw [ht,hs]) (by rw [ht',hp])
  have lists (a c : Fin 3) : side t a c = side s a c := by
    unfold side
    rw [ep]
  exact ⟨t,ht,(lists i j).trans hside,b,by rw [lists]; exact hb,by rw [ht',add_sub_cancel]⟩

end ParticleLoss.ShiftParity
