/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Terms
public import ParticleLoss.Families.Recovery
import Mathlib.Tactic

/-! # Four particles and the three survivor types -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K}

def expand (B : Finset (Fin q)) : Multiset (Fin q) :=
  if B.card = 4 then B.val else B.val + B.val

theorem mem_expand (i : Fin q) (B : Finset (Fin q)) : i ∈ expand B ↔ i ∈ B := by
  unfold expand
  split <;> simp

theorem quartic_unique (d : Augmented D) (k : Fin (K+1)) (i : Fin q) :
    ∃! X, quartic D k X ∧ i ∈ X := by
  cases k using Fin.cases with
  | zero =>
    refine ⟨Multiset.replicate 4 i,⟨Or.inl ⟨rfl,i,rfl⟩,by simp⟩,?_⟩
    rintro X ⟨(⟨_,j,rfl⟩ | ⟨a,ha,_⟩),hx⟩
    · rw [(Multiset.mem_replicate.mp hx).2]
    · exact (Fin.succ_ne_zero _ ha).elim
  | succ a =>
    obtain ⟨B,hb,hi⟩ := d.full a i
    refine ⟨expand B,⟨Or.inr ⟨a,rfl,B,hb,rfl⟩,(mem_expand _ _).mpr hi⟩,?_⟩
    rintro X ⟨(⟨ha,_⟩ | ⟨l,hl,C,hc,hx⟩),hx'⟩
    · exact (Fin.succ_ne_zero _ ha).elim
    · obtain rfl := Fin.succ_injective _ hl
      change X = expand C at hx
      rw [hx] at hx' ⊢
      exact congrArg expand (d.packing _ C B hc hb i ((mem_expand _ _).mp hx') hi)

theorem quartic_regular (d : Augmented D) (k) (X) (h : quartic D k X) : Regular 4 X := by
  rcases h with ⟨_,i,rfl⟩ | ⟨a,_,B,hb,rfl⟩
  · exact pure_regular i (by decide)
  rcases d.size a B hb with hc | hc
  · rw [ite_eq_left hc]
    exact square_regular B hc
  · rw [ite_eq_right (show B.card ≠ 4 by omega)]
    exact doubled_regular B hc

/-- A double in mode i and a single in mode j came from the pair,
with the lost particle in mode j. -/
theorem mixed_parent (d : Augmented D) (i j : Fin q) (ne : i ≠ j) :
    ∃ k, quartic D k ((i ::ₘ i ::ₘ j ::ₘ 0) + {j}) := by
  let A : Finset (Fin q) := {i,j}
  have ca : A.card = 2 := by simp [A,ne]
  obtain ⟨⟨k,B⟩,hb,hc,hs⟩ := (d.pairs A ca).exists
  have eq : A = B := eq_of_subset_of_card_le hs (by simpa [ca] using hc.le)
  subst B
  refine ⟨k.succ,Or.inr ⟨k,rfl,A,hb,?_⟩⟩
  rw [ite_eq_right (show A.card ≠ 4 by omega)]
  have val : A.val = i ::ₘ j ::ₘ 0 := insert_val_of_notMem (by simpa using ne : i ∉ ({j} : Finset (Fin q)))
  rw [val]
  simp only [Multiset.cons_add, zero_add]
  rw [Multiset.cons_swap j i]
  rfl

theorem quartic_cover (d : Augmented D) (Y : Occ q 3) :
    ∃ k i, quartic D k (Y.toMultiset + {i}) := by
  by_cases hn : Y.toMultiset.Nodup
  · obtain ⟨a,i,B,hb,hc,e⟩ := square_parent (t := 3) d.quads _ Y.property hn
    exact ⟨a.succ,i,Or.inr ⟨a,rfl,B,hb,by rw [ite_eq_left hc]; exact e⟩⟩
  obtain ⟨i,Z,rfl⟩ := Sym.exists_eq_cons_of_succ Y
  obtain ⟨j,Z,rfl⟩ := Sym.exists_eq_cons_of_succ Z
  obtain ⟨l,Z,rfl⟩ := Sym.exists_eq_cons_of_succ Z
  rw [Sym.eq_nil_of_card_zero Z] at hn ⊢
  change ¬ (i ::ₘ j ::ₘ l ::ₘ (0 : Multiset (Fin q))).Nodup at hn
  change ∃ k t, quartic D k ((i ::ₘ j ::ₘ l ::ₘ 0) + {t})
  by_cases ij : i = j
  · subst j
    by_cases il : i = l
    · subst l
      refine ⟨0,i,Or.inl ⟨rfl,i,?_⟩⟩
      rw [add_comm, Multiset.singleton_add]
      rfl
    · obtain ⟨k,hk⟩ := mixed_parent d i l il
      exact ⟨k,l,hk⟩
  by_cases il : i = l
  · subst l
    obtain ⟨k,hk⟩ := mixed_parent d i j ij
    exact ⟨k,j,by rw [Multiset.cons_swap j i]; exact hk⟩
  have jl : j = l := by
    by_contra ne
    exact hn (by simp [ij,il,ne])
  subst l
  obtain ⟨k,hk⟩ := mixed_parent d j i (Ne.symm ij)
  exact ⟨k,i,by rw [Multiset.cons_swap i j,Multiset.cons_swap i j]; exact hk⟩

theorem quartic_classes (hq : 2 ≤ q) (d : Augmented D) :
    6*(K+1) = (q+1)*(q+2) := by
  let i : Fin q := ⟨0,by omega⟩
  obtain ⟨four,two,total⟩ := augmented_degrees d i
  have id := Nat.choose_succ_right_eq (q-1) 1
  rw [Nat.choose_one_right, Nat.sub_sub] at id
  obtain _|_|n := q
  · omega
  · omega
  rw [show n+2-2 = n by omega, show n+2-1 = n+1 by omega] at id
  rw [show n+2-1 = n+1 by omega] at four two
  rw [total,two]
  nlinarith only [four,id]

theorem quartic_code (hq : 2 ≤ q) (d : Augmented D) :
    Attains 4 (quartic D) ∧ 6*(K+1) = (q+1)*(q+2) := by
  have hc := quartic_classes hq d
  have layout : Layout 4 (quartic D) := ⟨quartic_regular d,quartic_unique d,quartic_cover d⟩
  refine ⟨attains (by omega) (by decide) layout ?_,hc⟩
  change (K+1)*q = (q+4-2).choose 3
  rw [show q+4-2 = q+2 by omega]
  apply Nat.mul_right_cancel (show 0 < 6 by decide)
  rw [show (q+2).choose 3 * 6 = (q+2).choose 3 * (2+1) * 2 by ring,
    Nat.choose_succ_right_eq _ 2, Nat.add_sub_cancel, mul_right_comm ((q+2).choose 2) q 2,
    Nat.choose_succ_right_eq _ 1, Nat.choose_one_right, show q+2-1=q+1 by omega]
  calc
    _ = 6 * (K+1) * q := by ring
    _ = _ := by rw [hc]; ring

end ParticleLoss.Families
