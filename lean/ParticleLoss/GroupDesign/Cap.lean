/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Model
public import ParticleLoss.KirkmanGlue.Statements
import Mathlib.Tactic

/-! # A common point for all the groups -/

@[expose] public section
noncomputable section

namespace ParticleLoss.GroupDesign
open Finset Kirkman KirkmanGlue
variable {X Y G I : Type}

variable [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}

theorem capped (x : X) (a : G) :
    some x ∈ cap g B (.inl a) ↔ g x = a := by simp [cap,fiber]

theorem single (g : X → G) (B : I → Finset X) (x : X) :
    ∃! i, none ∈ cap g B i ∧ some x ∈ cap g B i := by
  refine ⟨.inl (g x),⟨none_mem_insertNone,(capped _ _).mpr rfl⟩,?_⟩
  rintro (a | i) ⟨hn,hx⟩
  · rw [(capped _ _).mp hx]
  · simp [cap] at hn

theorem balanced_proof (h : Design g B) : Balanced (cap g B) := by
  rintro (_|x) (_|y) hne
  · exact (hne rfl).elim
  · exact single g B y
  · simpa only [and_comm (a := none ∈ _)] using single g B x
  by_cases he : g x = g y
  · refine ⟨.inl (g x),⟨(capped _ _).mpr rfl,(capped _ _).mpr he.symm⟩,?_⟩
    rintro (a | i) ⟨hx,hy⟩
    · rw [(capped _ _).mp hx]
    · have eq := h.separate i x y ((mem_map' Function.Embedding.some).mp hx)
        ((mem_map' Function.Embedding.some).mp hy) he
      exact (hne (congrArg some eq)).elim
  obtain ⟨i,⟨hx,hy⟩,hu⟩ := h.cross x y he
  refine ⟨.inr i,⟨(mem_map' Function.Embedding.some).mpr hx,
    (mem_map' Function.Embedding.some).mpr hy⟩,?_⟩
  rintro (a | j) ⟨hx',hy'⟩
  · exact (he (((capped _ _).mp hx').trans ((capped _ _).mp hy').symm)).elim
  · exact congrArg Sum.inr (hu j ⟨(mem_map' Function.Embedding.some).mp hx',
      (mem_map' Function.Embedding.some).mp hy'⟩)

theorem fill_proof (h : Four g) (nine : K 1)
    (hs : ∀ a, ExistsAt (2*((fiber g a).card+1)+1)) :
    ExistsAt (2*(Fintype.card X+1)+1) := by
  obtain ⟨I,B,hd,hc⟩ := h
  rw [← Fintype.card_option]
  apply KirkmanGlue.closure (balanced_proof hd)
  rintro (a | i)
  · simpa only [cap,card_insertNone] using hs a
  · rw [cap,card_map,hc]
    exact nine

end ParticleLoss.GroupDesign
