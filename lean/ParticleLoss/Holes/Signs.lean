/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Channel
import Mathlib.Tactic

/-! # The fermionic anticommutator and the signed complement -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

open SquareFree

theorem eps_sq (B : Finset (Fin q)) (i : Fin q) : eps B i * eps B i = 1 :=
  parity_sq true B {i}

theorem eps_real (B : Finset (Fin q)) (i : Fin q) : conj (eps B i) = eps B i := by
  simp [eps,parity]

theorem eps_union {A B : Finset (Fin q)} (disj : Disjoint A B) (i : Fin q) :
    eps (A ∪ B) i = eps A i * eps B i := by
  simp only [eps,parity,↓reduceIte,crossing_union _ _ _ disj,pow_add]

theorem eps_insert {B : Finset (Fin q)} {i : Fin q} (hi : i ∉ B) (j : Fin q) :
    eps (insert i B) j = (if j < i then -1 else 1) * eps B j := by
  have sing : eps ({i} : Finset (Fin q)) j = if j < i then -1 else 1 := by
    by_cases h : j < i <;> simp [eps,parity,crossings,filter_singleton,h]
  rw [← singleton_union, eps_union (disjoint_singleton_left.mpr hi), sing]

theorem eps_self (B : Finset (Fin q)) (i : Fin q) :
    eps (insert i B) i = eps B i := by
  by_cases h : i ∈ B
  · rw [insert_eq_of_mem h]
  · simp [eps_insert h]

theorem eps_erase {B : Finset (Fin q)} {i : Fin q} (hi : i ∈ B) (j : Fin q) :
    eps B j = (if j < i then -1 else 1) * eps (B.erase i) j := by
  simpa only [insert_erase hi] using eps_insert (notMem_erase i B) j

theorem anticommutator (i j : Fin q) (x : State q) :
    removeMode i (addMode j x) + addMode j (removeMode i x) =
      if i = j then x else 0 := by
  funext B
  by_cases eq : i = j
  · subst j
    by_cases hi : i ∈ B
    · have e : eps (B.erase i) i = eps B i := by
        rw [← eps_self (B.erase i) i,insert_erase hi]
      simp [addMode,removeMode,hi,insert_erase hi,e,← mul_assoc,eps_sq]
    · simp [addMode,removeMode,hi,eps_self,erase_insert hi,← mul_assoc,eps_sq]
  rw [ite_eq_right eq,Pi.add_apply,Pi.zero_apply]
  by_cases hi : i ∈ B
  · simp [removeMode,addMode,hi,eq]
  by_cases hj : j ∈ B
  · simp only [removeMode,addMode,hi,hj,mem_insert,mem_erase,or_true,and_false,↓reduceIte]
    rw [eps_insert hi,eps_erase hj i,erase_insert_of_ne eq]
    rcases lt_or_gt_of_ne eq with lt | gt
    · rw [ite_eq_left lt,ite_eq_right (not_lt_of_ge lt.le)]
      ring
    · rw [ite_eq_left gt,ite_eq_right (not_lt_of_ge gt.le)]
      ring
  · simp [removeMode,addMode,hi,hj,Ne.symm eq]

theorem twist_unit (B : Finset (Fin q)) : twist B * conj (twist B) = 1 := by
  unfold twist
  rw [map_prod, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => parity_unit true _ _

theorem hole_action (i : Fin q) (x : State q) :
    removeMode i (holes x) = holes (addMode i x) := by
  funext B
  by_cases hi : i ∈ B
  · simp [removeMode,holes,addMode,hi]
  · have phase : eps B i * eps univ i = eps Bᶜ i := by
      have e := eps_union (show Disjoint B Bᶜ from disjoint_compl_right) i
      rw [union_compl] at e
      rw [e,← mul_assoc,eps_sq,one_mul]
    have ht : twist (insert i B) = eps univ i * twist B := prod_insert hi
    simp only [holes,removeMode,addMode,mem_compl,hi,not_false_eq_true,
      ↓reduceIte,ht,compl_insert]
    rw [← phase]
    ring

end ParticleLoss.Holes
