/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Terms
public import ParticleLoss.Families.Recovery
import Mathlib.Tactic

/-! # Three particles and the missing-point classes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K}

theorem empty_class (hq : 1 ≤ q) (d : Uniform D 3 2) (full : Full D) :
    Uniform (extend D) 3 2 ∧ (∀ B, ¬ extend D 0 B) ∧ 2*(K+1) = q+1 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rintro k B ⟨a,rfl,h⟩
    exact d.size a B h
  · rintro k B C ⟨a,rfl,h⟩ ⟨b,e,g⟩
    obtain rfl := Fin.succ_injective _ e
    exact d.packing _ B C h g
  · intro A hA
    obtain ⟨⟨k,B⟩,⟨h,hb,ha⟩,unique⟩ := d.steiner A hA
    refine ⟨(k.succ,B),⟨⟨k,rfl,h⟩,hb,ha⟩,?_⟩
    rintro ⟨l,C⟩ ⟨⟨a,e,g⟩,hc,hs⟩
    change a.succ = l at e
    have eq : (a,C) = (k,B) := unique (a,C) ⟨g,hc,hs⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext e.symm rfl
  · rintro B ⟨a,e,_⟩
    exact Fin.succ_ne_zero a e
  · let i : Fin q := ⟨0,hq⟩
    classical
    have ht (k) : Through D 3 i k := by
      obtain ⟨B,hb,hi⟩ := full k i
      exact ⟨B,hb,d.size k B hb,hi⟩
    have hc := triple_degree d i
    simp [degree,ht] at hc
    omega

theorem cubic_unique (d : Uniform D 3 2) (k : Fin K) (i : Fin q) :
    ∃! X, cubic D k X ∧ i ∈ X := by
  by_cases h : Through D 3 i k
  · obtain ⟨B,hb,hc,hi⟩ := h
    refine ⟨B.val,⟨Or.inl ⟨B,hb,rfl⟩,hi⟩,?_⟩
    rintro X ⟨(⟨C,hg,rfl⟩ | ⟨j,hj,rfl⟩),hx⟩
    · rw [d.packing k C B hg hb i hx hi]
    · obtain rfl := (Multiset.mem_replicate.mp hx).2
      exact (hj ⟨B,hb,hc,hi⟩).elim
  · refine ⟨Multiset.replicate 3 i,⟨Or.inr ⟨i,h,rfl⟩,by simp⟩,?_⟩
    rintro X ⟨(⟨B,hb,rfl⟩ | ⟨j,hj,rfl⟩),hx⟩
    · exact (h ⟨B,hb,d.size k B hb,hx⟩).elim
    · rw [(Multiset.mem_replicate.mp hx).2]

theorem cubic_layout (d : Uniform D 3 2) (classes : 2*K = q+1) : Layout 3 (cubic D) := by
  refine ⟨?_,cubic_unique d,?_⟩
  · rintro k X (⟨B,hb,rfl⟩ | ⟨i,_,rfl⟩)
    · exact square_regular B (d.size k B hb)
    · exact pure_regular i (by decide)
  intro Y
  by_cases hn : Y.toMultiset.Nodup
  · obtain ⟨k,i,B,hb,_,eq⟩ := square_parent (t := 2) d.steiner _ Y.property hn
    exact ⟨k,i,Or.inl ⟨B,hb,eq⟩⟩
  · obtain ⟨i,Z,rfl⟩ := Sym.exists_eq_cons_of_succ Y
    obtain ⟨j,Z,rfl⟩ := Sym.exists_eq_cons_of_succ Z
    rw [Sym.eq_nil_of_card_zero Z] at hn ⊢
    have e : i = j := by
      by_contra ne
      apply hn
      change (i ::ₘ j ::ₘ (0 : Multiset (Fin q))).Nodup
      simp [ne]
    subst j
    obtain ⟨k,hk⟩ := (missed_once d classes i).exists
    exact ⟨k,i,Or.inr ⟨i,hk,by rw [add_comm,Multiset.singleton_add]; rfl⟩⟩

theorem cubic_code (hq : 1 ≤ q) (d : Uniform D 3 2) (classes : 2*K = q+1) :
    Attains 3 (cubic D) ∧ K = (q+1)/2 := by
  refine ⟨attains hq (by decide) (cubic_layout d classes) ?_,by omega⟩
  change K*q = (q+3-2).choose 2
  rw [show q+3-2 = q+1 by omega]
  apply Nat.mul_right_cancel (show 0 < 2 by decide)
  rw [Nat.choose_succ_right_eq _ 1, Nat.choose_one_right, Nat.add_sub_cancel, ← classes]
  ring

end ParticleLoss.Families
