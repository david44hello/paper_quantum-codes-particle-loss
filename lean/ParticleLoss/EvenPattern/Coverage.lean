/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPattern.Model
public import ParticleLoss.EvenJoin.Statements
public import ParticleLoss.ShiftParity.Statements
import Mathlib.Tactic

/-! # Covering each external target with shifts of prescribed parity -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPattern
open Finset ParticleLoss.EvenJoin ParticleLoss.SlotCount
open ParticleLoss.FrameTests (Partitions listed)
open ParticleLoss.ShiftParity (shift total)
variable {n : Shape}

open ParticleLoss.ShiftParity (prescribe order_three)

/-- The even group size makes parity additive. -/
theorem parity_add {n : Shape} (x y : Position n) : parity (x+y) = parity x + parity y := by
  have hd : 2 ∣ width n := ⟨6*n.k+n.h+4,by unfold width; omega⟩
  apply Fin.ext
  simp only [parity,Fin.val_add,Nat.mod_mod_of_dvd _ hd]
  exact Nat.add_mod _ _ _

/-- At a fixed group the two neighbors get opposite lists. -/
theorem split_lists {n : Shape} (t : FullRow n) (i : Fin 3) :
    side t i (i+1) ≠ side t i (i+2) := by
  have h : i+2 ≠ i+1 := by exact fun he => absurd (add_left_cancel he) (by decide)
  simp [side,h]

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

theorem any_parity (n : Shape) (p : Fin 2) : ∃ z : Position n, parity z = p := by
  have h : p.val < width n := by unfold width; omega
  exact ⟨⟨p.val,h⟩,Fin.ext (Nat.mod_eq_of_lt p.isLt)⟩

/-- Fixing the repeated group's shift and its required edge list still
allows any singleton to be hit by the other group's selected odd edge. -/
theorem reach {n : Shape} (i j : Fin 3) (hne : i ≠ j) (x y : Position n)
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

/-- A set not confined to a single piece meets two distinct groups. -/
theorem two_groups {n : Shape} (A : Finset (Ground n)) (he : external A) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ x y, pt i x ∈ A ∧ pt j y ∈ A := by
  have other (i : Fin 3) : ∃ j : Fin 3, j ≠ i ∧ ∃ x, pt j x ∈ A := by
    have ht : ¬ A ⊆ piece n i := fun h => he ⟨i,h⟩
    obtain ⟨a,ha,hout⟩ := not_subset.mp ht
    rcases a with a | ⟨j,x⟩
    · exact (hout (inl_mem_disjSum.mpr (mem_univ _))).elim
    · exact ⟨j,fun e => hout ((belongs _ _ _).mpr e.symm),x,ha⟩
  obtain ⟨i,_,x,hx⟩ := other 0
  obtain ⟨j,hj,y,hy⟩ := other i
  exact ⟨i,j,hj.symm,x,y,hx,hy⟩

theorem distinct {i j : Fin 3} (hne : i ≠ j) (x y : Position n) :
    pt i x ≠ pt j y := fun e => hne (Prod.mk.inj (Sum.inr.inj e)).1

/-- A crossing pair must be one of the prescribed cross pairs. -/
theorem cross_pairs {n : Shape} (H : Pattern n) (h : Tests H) : Covers H external 2 2 := by
  intro A ha he
  obtain ⟨i,j,hne,x,y,hx,hy⟩ := two_groups A he
  obtain ⟨k,hk⟩ := h.pairs _ _ hne x y
  have hc := card_pair_eq_two_iff.mpr (distinct hne x y)
  have eq : {pt i x,pt j y} = A := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (le_of_eq (ha.trans hc.symm))
  exact ⟨k,_,hk,hc,eq.symm.subset⟩

theorem third (H : Pattern n) (h : Tests H) {i j : Fin 3} (hne : i ≠ j)
    (x y : Position n) (z : Ground n) (hz : z ∉ ({pt i x,pt j y} : Finset (Ground n))) :
    meets H (pt i x) (pt j y) z := by
  rcases z with a | ⟨l,w⟩
  · exact h.stems _ _ hne _ _ _
  by_cases hi : l = i
  · subst l
    have nx : x ≠ w := by rintro rfl; exact hz (mem_insert_self _ _)
    obtain ⟨k,B,hb,hx,hw,hy⟩ := h.double i j hne x w y nx
    exact ⟨k,B,hb,hx,hy,hw⟩
  by_cases hj : l = j
  · subst l
    have ny : y ≠ w := by rintro rfl; exact hz (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨k,B,hb,hy,hw,hx⟩ := h.double j i hne.symm y w x ny
    exact ⟨k,B,hb,hx,hy,hw⟩
  let f : Fin 3 → Position n := fun u => if u = i then x else if u = j then y else w
  obtain ⟨k,B,hb,inc⟩ := h.across f
  exact ⟨k,B,hb,by simpa [f] using inc i,by simpa [f,hne.symm] using inc j,
    by simpa [f,hi,hj,pt] using inc l⟩

/-- The third point is a shared point, repeats a group, or is in the third group. -/
theorem triples {n : Shape} (H : Pattern n) (h : Tests H) : Covers H external 4 3 := by
  intro A ha he
  obtain ⟨i,j,hne,x,y,hx,hy⟩ := two_groups A he
  have hc := card_pair_eq_two_iff.mpr (distinct hne x y)
  obtain ⟨z,hz,rfl⟩ := exists_eq_insert_iff.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),by rw [hc,ha]⟩
  obtain ⟨k,B,hb,hxB,hyB,hzB⟩ := third H h hne x y z hz
  have sub := insert_subset hzB (insert_subset hxB (singleton_subset_iff.mpr hyB))
  have hl := card_le_card sub
  exact ⟨k,B,hb,((h.rows k).size _ hb).resolve_right (by omega),sub⟩

theorem covered (H : Pattern n) (h : Tests H) : CoversAll H active external :=
  ⟨fun k => (h.rows k).size,fun k => (h.rows k).support,fun k => (h.rows k).row,
    triples H h,cross_pairs H h⟩

end ParticleLoss.EvenPattern
