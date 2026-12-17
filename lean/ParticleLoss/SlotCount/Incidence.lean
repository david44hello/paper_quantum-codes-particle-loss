/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SlotCount.Proof
import Mathlib.Tactic

/-! # Recovering the unique label and block -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SlotCount
open Finset ParticleLoss.Relabel
variable {V I : Type}

variable {D : Table V I} {X : I → Finset V} {E : Finset V → Prop}
variable [DecidableEq V]

theorem quad_slot (h : CoversAll D X E) (A : Subsets V 3)
    {i : I} {B : Finset V} (hb : D i B) (hc : B.card = 4) (hi : A.val ⊆ B) :
    ∃ s : Slot X, Hit D s (.inl A) ∧ s.1 = i ∧ s.2.val ∈ B := by
  obtain ⟨x,hx,rfl⟩ := exists_eq_insert_iff.mpr ⟨hi,by rw [A.property,hc]⟩
  have hm := mem_insert_self x A.val
  exact ⟨⟨i,x,h.support _ _ hb hm⟩,⟨_,hb,hc,hm,erase_insert hx⟩,rfl,hm⟩

theorem quad_exact (h : CoversAll D X E) (g : Sharp D X E) : Exact D E 4 3 := by
  intro A ha
  constructor
  · intro i B hb hc hi
    obtain ⟨s,hs,_,_⟩ := quad_slot h ⟨A,ha⟩ hb hc hi
    exact (g s _ hs).1
  · intro he
    obtain ⟨i,B,hb,hc,hi⟩ := h.quads A ha he
    obtain ⟨s,hs,rfl,hx⟩ := quad_slot h ⟨A,ha⟩ hb hc hi
    refine ⟨(s.1,B),⟨hb,hc,hi⟩,?_⟩
    rintro ⟨j,C⟩ ⟨hd,hk,hsub⟩
    change D j C at hd
    obtain ⟨u,hu,rfl,hy⟩ := quad_slot h ⟨A,ha⟩ hd hk hsub
    have eq := (g s _ hs).2 u hu
    subst u
    exact Prod.ext rfl ((h.row _ _ s.2.property).unique ⟨hd,hy⟩ ⟨hb,hx⟩)

theorem pair_exact (h : CoversAll D X E) (g : Sharp D X E) : Exact D E 2 2 := by
  intro A ha
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  let a : Target V := .inr ⟨⟨A,ha⟩,x,hx⟩
  constructor
  · intro i B hb hc hi
    have he := eq_of_subset_of_card_le hi (le_of_eq (hc.trans ha.symm))
    subst B
    exact (g ⟨i,x,h.support _ _ hb hx⟩ a ⟨hb,rfl⟩).1
  · intro he
    obtain ⟨i,B,hb,hc,hi⟩ := h.pairs A ha he
    have eq := eq_of_subset_of_card_le hi (le_of_eq (hc.trans ha.symm))
    subst B
    refine ⟨(i,A),⟨hb,ha,Subset.rfl⟩,?_⟩
    rintro ⟨j,C⟩ ⟨hd,hk,hsub⟩
    change D j C at hd
    have eq' : A = C := eq_of_subset_of_card_le hsub (le_of_eq (hk.trans ha.symm))
    subst C
    have same := (g ⟨i,x,h.support _ _ hb hx⟩ a ⟨hb,rfl⟩).2
      ⟨j,x,h.support _ _ hd hx⟩ ⟨hd,rfl⟩
    exact Prod.ext (congrArg Sigma.fst same) rfl

omit [DecidableEq V] in
/-- With at most one occupied slot per required target on average,
coverage forces uniqueness and excludes all unintended incidences. -/
theorem incidence [Fintype V] [Fintype I] (D : Table V I) (X : I → Finset V)
    (E : Finset V → Prop) (h : CoversAll D X E)
    (hc : Fintype.card (Slot X) ≤ Nat.card {p : Target V // E (points p)}) :
    Exact D E 4 3 ∧ Exact D E 2 2 := by
  classical
  have g := sharp h hc
  exact ⟨quad_exact h g,pair_exact h g⟩

end ParticleLoss.SlotCount
