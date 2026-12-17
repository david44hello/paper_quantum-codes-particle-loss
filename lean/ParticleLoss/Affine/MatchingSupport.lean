/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Channels
import Mathlib.Tactic

/-! # Repeated occupations for the matching subcode -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {M : Blocks q K}

theorem matching_term (m : Uniform M 2 2) {k X} (h : quartic M k X) :
    Regular 4 X ∧ ∀ i, Even (X.count i) := by
  rcases h with ⟨_,j,rfl⟩ | ⟨a,_,B,hb,rfl⟩
  · refine ⟨pure_regular _ (by decide),?_⟩
    intro i
    rw [Multiset.count_replicate]
    split <;> decide
  · have size := m.size a B hb
    rw [ite_eq_right (by omega : B.card ≠ 4)]
    refine ⟨doubled_regular B size,fun i => ?_⟩
    rw [Multiset.count_add]
    exact ⟨_,rfl⟩

theorem matching_unique (m : Uniform M 2 2) (f : Full M) (k : Fin (K+1)) (i : Fin q) :
    ∃! X, quartic M k X ∧ i ∈ X := by
  cases k using Fin.cases with
  | zero =>
    refine ⟨Multiset.replicate 4 i,⟨Or.inl ⟨rfl,i,rfl⟩,by simp⟩,?_⟩
    rintro X ⟨(⟨_,j,rfl⟩ | ⟨a,ha,_⟩),hx⟩
    · rw [(Multiset.mem_replicate.mp hx).2]
    · exact (Fin.succ_ne_zero _ ha).elim
  | succ a =>
    obtain ⟨B,hb,hi⟩ := f a i
    refine ⟨expand B,⟨Or.inr ⟨a,rfl,B,hb,rfl⟩,(mem_expand _ _).mpr hi⟩,?_⟩
    rintro X ⟨(⟨ha,_⟩ | ⟨l,hl,C,hc,hx⟩),hx'⟩
    · exact (Fin.succ_ne_zero _ ha).elim
    · obtain rfl := Fin.succ_injective _ hl
      change X = expand C at hx
      rw [hx] at hx' ⊢
      exact congrArg expand (m.packing _ C B hc hb i ((mem_expand _ _).mp hx') hi)

theorem matching_label (m : Uniform M 2 2) {k l X}
    (h : quartic M k X) (g : quartic M l X) : k = l := by
  have size {a B} (hb : M a B) : (expand B).toFinset = B := by
    unfold expand
    split <;> simp
  have pure (i : Fin q) : (Multiset.replicate 4 i).toFinset.card = 1 := by
    rw [Multiset.toFinset_replicate]
    simp
  rcases h with ⟨rfl,i,rfl⟩ | ⟨a,rfl,B,hb,rfl⟩
  · rcases g with ⟨rfl,_⟩ | ⟨c,_,C,hc,e⟩
    · rfl
    · have contradict := pure i
      change _ = expand C at e
      rw [e,size hc,m.size c C hc] at contradict
      contradiction
  · rcases g with ⟨_,i,e⟩ | ⟨c,rfl,C,hc,e⟩
    · have contradict := pure i
      change expand B = _ at e
      rw [← e,size hb,m.size a B hb] at contradict
      contradiction
    · change expand B = expand C at e
      have same : B = C := (size hb).symm.trans ((congrArg Multiset.toFinset e).trans (size hc))
      subst C
      have eq : (a,B) = (c,B) :=
        (m.steiner B (m.size a B hb)).unique ⟨hb,m.size a B hb,Subset.rfl⟩
          ⟨hc,m.size c B hc,Subset.rfl⟩
      exact congrArg Fin.succ (Prod.mk.inj eq).1

/-- The lost mode is the unique mode of odd multiplicity in the survivor. -/
theorem matching_injective (m : Uniform M 2 2) {k l} {Y : Multiset (Fin q)} {T S : Boson.Occ q 1}
    (ht : quartic M k (Y + (T : Boson.Occ q 1).toMultiset))
    (hs : quartic M l (Y + (S : Boson.Occ q 1).toMultiset)) :
    (k,T) = (l,S) := by
  obtain ⟨i,rfl⟩ := (Equality.mode_bijective q).surjective T
  obtain ⟨j,rfl⟩ := (Equality.mode_bijective q).surjective S
  have same : i = j := by
    by_contra ne
    obtain ⟨x,hx⟩ := (matching_term m ht).2 i
    obtain ⟨y,hy⟩ := (matching_term m hs).2 i
    simp only [Equality.mode_value,Multiset.count_add,Multiset.count_singleton_self,
      Multiset.count_singleton,ite_eq_right ne] at hx hy
    omega
  subst j
  exact Prod.ext (matching_label m ht hs) rfl

end ParticleLoss.Affine
