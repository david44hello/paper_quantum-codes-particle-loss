/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Pairing.Model
public import ParticleLoss.Families.Statements
import Mathlib.Tactic

/-! # Nonzero cyclic translations within a matching -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Pairing
open Finset ParticleLoss.Families
variable {q K L : ℕ}

open scoped Classical

abbrev Edge (M : Blocks q K) (k : Fin K) := {A : Side q // M k A}
abbrev Slot (M : Blocks q K) (k : Fin K) := Fin (Fintype.card (Edge M k))
abbrev Key (M : Blocks q K) := Σ k : Fin K, {s : Slot M k // s.val ≠ 0}

def pos (M : Blocks q K) (k : Fin K) : Edge M k ≃ Slot M k := Fintype.equivFin _

def joined (M : Blocks q K) (j : Key M) (A B : Side q) : Prop :=
  ∃ (ha : M j.1 A) (hb : M j.1 B),
    pos M j.1 ⟨B,hb⟩ = pos M j.1 ⟨A,ha⟩ + j.2.val

variable {M : Blocks q K} {A B : Side q} {k : Fin K}

theorem key_edge (hm : Uniform M 2 2) (ha : A.card = 2) : ∃! k, M k A := by
  obtain ⟨⟨k,B⟩,⟨hb,hc,hs⟩,hu⟩ := hm.steiner A ha
  change M k B at hb
  have eq : A = B := eq_of_subset_of_card_le hs (le_of_eq (hc.trans ha.symm))
  subst B
  exact ⟨k,hb,fun l hl => congrArg Prod.fst (hu (l,A) ⟨hl,ha,Subset.rfl⟩)⟩

theorem size_ne (hq : 2 ≤ q) (hf : Full M) (k : Fin K) :
    NeZero (Fintype.card (Edge M k)) := by
  obtain ⟨A,ha,_⟩ := hf k ⟨0,by omega⟩
  exact ⟨(Fintype.card_pos_iff.mpr ⟨⟨A,ha⟩⟩).ne'⟩

theorem distinct (j : Key M) (h : joined M j A B) : A ≠ B := by
  obtain ⟨ha,hb,hs⟩ := h
  intro e
  subst B
  let _ : NeZero (Fintype.card (Edge M j.1)) := ⟨Nat.ne_zero_of_lt j.2.val.isLt⟩
  have he : j.2.val = 0 := add_left_cancel ((hs.symm).trans (add_zero _).symm)
  exact j.2.property (congrArg Fin.val he)

theorem forms (hm : Uniform M 2 2) (j : Key M) (h : joined M j A B) :
    A.card = 2 ∧ B.card = 2 ∧ Disjoint A B := by
  have ne := distinct j h
  obtain ⟨ha,hb,_⟩ := h
  exact ⟨hm.size _ _ ha,hm.size _ _ hb,disjoint_left.mpr fun x hx hy =>
    ne (hm.packing _ _ _ ha hb x hx hy)⟩

theorem unique_key (hm : Uniform M 2 2) (ha : M k A) (hb : M k B) (ne : A ≠ B) :
    ∃! j, joined M j A B := by
  let _ : NeZero (Fintype.card (Edge M k)) :=
    ⟨(Fintype.card_pos_iff.mpr ⟨⟨A,ha⟩⟩).ne'⟩
  let a := pos M k ⟨A,ha⟩
  let b := pos M k ⟨B,hb⟩
  have hn : (b-a).val ≠ 0 := by
    intro eq
    have he : b-a = 0 := Fin.ext eq
    exact ne (congrArg Subtype.val ((pos M k).injective (sub_eq_zero.mp he).symm))
  refine ⟨⟨k,b-a,hn⟩,⟨ha,hb,show b = a + (b-a) by abel⟩,?_⟩
  rintro ⟨l,s⟩ ⟨hl,hl',hs⟩
  have he : l = k := (key_edge hm (hm.size _ _ ha)).unique hl ha
  subst l
  congr 1
  apply Subtype.ext
  change s.val = b-a
  change b = a + s.val at hs
  rw [hs]
  abel

theorem each_left (hm : Uniform M 2 2) (hf : Full M) (j : Key M) (x : Fin q) :
    ∃! p : Side q × Side q, joined M j p.1 p.2 ∧ x ∈ p.1 := by
  obtain ⟨A,ha,hx⟩ := hf j.1 x
  obtain ⟨⟨B,hb⟩,he⟩ := (pos M j.1).surjective (pos M j.1 ⟨A,ha⟩ + j.2.val)
  refine ⟨(A,B),⟨⟨ha,hb,he⟩,hx⟩,?_⟩
  rintro ⟨C,D⟩ ⟨⟨hc,hd,hs⟩,hc'⟩
  have eq : C = A := hm.packing _ _ _ hc ha x hc' hx
  subst C
  exact Prod.ext rfl (congrArg Subtype.val ((pos M j.1).injective (hs.trans he.symm)))

theorem each_right (hq : 2 ≤ q) (hm : Uniform M 2 2) (hf : Full M) (j : Key M) (x : Fin q) :
    ∃! p : Side q × Side q, joined M j p.1 p.2 ∧ x ∈ p.2 := by
  let _ := size_ne hq hf j.1
  obtain ⟨B,hb,hx⟩ := hf j.1 x
  obtain ⟨⟨A,ha⟩,he⟩ := (pos M j.1).surjective (pos M j.1 ⟨B,hb⟩ - j.2.val)
  have he' := (eq_sub_iff_add_eq.mp he).symm
  refine ⟨(A,B),⟨⟨ha,hb,he'⟩,hx⟩,?_⟩
  rintro ⟨C,D⟩ ⟨⟨hc,hd,hs⟩,hd'⟩
  have eq : D = B := hm.packing _ _ _ hd hb x hd' hx
  subst D
  exact Prod.ext (congrArg Subtype.val ((pos M j.1).injective
    (add_right_cancel (hs.symm.trans he')))) rfl

end ParticleLoss.Pairing
