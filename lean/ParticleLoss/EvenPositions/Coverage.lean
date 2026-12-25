/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPositions.Model
public import ParticleLoss.EvenPattern.Statements
import Mathlib.Tactic

/-! # The first group omits two ends and the other groups omit two centers -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPositions
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern
open ParticleLoss.ShiftParity (total)
variable {n : Shape}

theorem val_pos (x : Position n) : pos x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem pos_add (a b : ℕ) : pos (n := n) (a+b) = pos a + pos b := by
  apply Fin.ext
  exact Nat.add_mod a b (width n)

theorem pos_cycle (a : ℕ) : pos (n := n) (a+width n) = pos a := by
  exact Fin.ext (Nat.add_mod_right _ _)

theorem pos_parity (a : ℕ) : (parity (pos (n := n) a)).val = a % 2 :=
  Nat.mod_mod_of_dvd _ (show 2 ∣ width n from ⟨6*n.k+n.h+4,by unfold width; omega⟩)

/-- The first segment is covered by the symmetric pairs and the displaced center. -/
theorem beginning {n : Shape} (a : ℕ) (ha : a < 4*n.k+2) :
    ∃ k : Double n, pos a ∈ doubleEdge k := by
  by_cases h : a ≤ 2*n.k
  · exact ⟨⟨a,by omega⟩,mem_insert_self _ _⟩
  by_cases e : a = 4*n.k+1
  · refine ⟨⟨2*n.k,by omega⟩,?_⟩
    simp [doubleEdge,e]
  · refine ⟨⟨4*n.k-a,by omega⟩,?_⟩
    have hn : 4*n.k-a ≠ 2*n.k := by omega
    have he : 4*n.k-(4*n.k-a) = a := by omega
    simp [doubleEdge,hn,he]

theorem index_of (n : Shape) (i : Fin 3) (j : ℕ) (hj : j ≤ 2*n.k) (hne : j ≠ omitted n i) :
    ∃ u : Fin 2, ∃ k : Fin n.k, index i u k = j := by
  by_cases h : j < n.k
  · exact ⟨0,⟨j,h⟩,rfl⟩
  by_cases hi : i = 0
  · simp only [omitted,hi,↓reduceIte] at hne
    exact ⟨1,⟨j-n.k,by omega⟩,by simp [index,hi]; omega⟩
  · simp only [omitted,hi,↓reduceIte] at hne
    exact ⟨1,⟨j-(n.k+1),by omega⟩,by simp [index,hi]; omega⟩

/-- Every retained edge has one point of each parity. -/
theorem opposite {n : Shape} (i : Fin 3) (u : Fin 2) (k : Fin n.k) :
    EvenPattern.Opposite (oddEdge i u k) := by
  refine ⟨pos (low n i + index i u k),mem_insert_self _ _,
    pos (high n i - index i u k),mem_insert_of_mem (mem_singleton_self _),?_⟩
  intro eq
  have he := congrArg Fin.val eq
  rw [pos_parity,pos_parity] at he
  have hb : index i u k ≤ 2*n.k := by unfold index; split_ifs <;> omega
  generalize index i u k = j at hb he
  fin_cases i <;> norm_num [low,high,stem] at he <;> omega

theorem odd_positions (i : Fin 3) (a : ℕ)
    (ha : (low n i ≤ a ∧ a ≤ low n i+2*n.k ∧ a ≠ low n i+omitted n i) ∨
      (high n i-2*n.k ≤ a ∧ a ≤ high n i ∧ a ≠ high n i-omitted n i)) :
    ∃ u, ∃ k : Fin n.k, pos a ∈ oddEdge (n := n) i u k := by
  rcases ha with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · obtain ⟨u,k,hk⟩ := index_of n i (a-low n i) (by omega) (by omega)
    exact ⟨u,k,by simp [oddEdge,hk,Nat.add_sub_of_le h1]⟩
  · obtain ⟨u,k,hk⟩ := index_of n i (high n i-a) (by omega) (by omega)
    have he : high n i - (high n i-a) = a := by omega
    exact ⟨u,k,by simp [oddEdge,hk,he]⟩

/-- The positions used by the translated classes cover each group. -/
theorem full {n : Shape} (i : Fin 3) (x : Position n) :
    (∃ a, special a i = x) ∨ (∃ k, x ∈ doubleEdge k) ∨
    (∃ j, j ≠ i ∧ ∃ k, companion j k i = x) ∨
    (∃ u k, x ∈ oddEdge i u k) ∨ (∃ j, j ≠ i ∧ spare i j = x) := by
  have hx : x.val < 12*n.k+6+stem n := by
    have ht : x.val < width n := x.isLt
    unfold width at ht
    unfold stem
    omega
  rw [← val_pos x]
  by_cases hh : x.val < 4*n.k+2
  · exact .inr (.inl (beginning _ hh))
  fin_cases i
  · by_cases ha : 4*n.k+2 ≤ x.val ∧ x.val < 4*n.k+2+stem n
    · refine .inl ⟨⟨x.val-(4*n.k+2),by omega⟩,?_⟩
      norm_num [special]
      congr 1
      omega
    by_cases hb : x.val = 6*n.k+2+stem n
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [hb]; rfl⟩)))
    by_cases hc : x.val = 10*n.k+4+stem n
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [hc]; rfl⟩)))
    by_cases hw1 : 6*n.k+3+stem n ≤ x.val ∧ x.val ≤ 8*n.k+3+stem n
    · refine .inr (.inr (.inl ⟨1,by decide,⟨x.val-(6*n.k+3+stem n),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw2 : 10*n.k+5+stem n ≤ x.val ∧ x.val ≤ 12*n.k+5+stem n
    · refine .inr (.inr (.inl ⟨2,by decide,⟨x.val-(10*n.k+5+stem n),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high,omitted]; omega)))))
  · by_cases ha : 4*n.k+2 ≤ x.val ∧ x.val < 4*n.k+2+stem n
    · refine .inl ⟨⟨4*n.k+1+stem n-x.val,by omega⟩,?_⟩
      norm_num [special]
      congr 1
      omega
    by_cases hb : x.val = 7*n.k+3+stem n
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [hb]; rfl⟩)))
    by_cases hc : x.val = 9*n.k+4+stem n
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [hc]; rfl⟩)))
    by_cases hw0 : 4*n.k+2+stem n ≤ x.val ∧ x.val ≤ 6*n.k+2+stem n
    · refine .inr (.inr (.inl ⟨0,by decide,⟨x.val-(4*n.k+2+stem n),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw2 : 10*n.k+5+stem n ≤ x.val ∧ x.val ≤ 12*n.k+5+stem n
    · refine .inr (.inr (.inl ⟨2,by decide,⟨12*n.k+5+stem n-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high,omitted]; omega)))))
  · by_cases ha : 10*n.k+5 ≤ x.val ∧ x.val < 10*n.k+5+stem n
    · refine .inl ⟨⟨x.val-(10*n.k+5),by omega⟩,?_⟩
      norm_num [special]
      congr 1
      omega
    by_cases hb : x.val = 5*n.k+2
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [hb]; rfl⟩)))
    by_cases hc : x.val = 7*n.k+3
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [hc]; rfl⟩)))
    by_cases hw0 : 8*n.k+4 ≤ x.val ∧ x.val ≤ 10*n.k+4
    · refine .inr (.inr (.inl ⟨0,by decide,⟨10*n.k+4-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n.k+5+stem n ≤ x.val ∧ x.val ≤ 12*n.k+5+stem n
    · refine .inr (.inr (.inl ⟨1,by decide,⟨12*n.k+5+stem n-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high,omitted]; omega)))))

end ParticleLoss.EvenPositions
