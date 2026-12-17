/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourPositions.Model
public import ParticleLoss.FourPattern.Statements
import Mathlib.Tactic

/-! # Symmetric edges and the slot intervals -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourPositions
open Finset ParticleLoss.FourJoin ParticleLoss.FourPattern
open ParticleLoss.ShiftParity (total)
variable {n : ℕ}

theorem val_pos (x : Position n) : pos x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem pos_add (a b : ℕ) : pos (n := n) (a+b) = pos a + pos b := by
  apply Fin.ext
  exact Nat.add_mod a b (width n)

theorem pos_cycle (a : ℕ) : pos (n := n) (a+width n) = pos a := by
  exact Fin.ext (Nat.add_mod_right _ _)

theorem pos_parity (a : ℕ) : (parity (pos (n := n) a)).val = a % 2 :=
  Nat.mod_mod_of_dvd _ (show 2 ∣ width n from ⟨6*n+5,by unfold width; omega⟩)

/-- The first segment is covered by the symmetric pairs and the displaced center. -/
theorem beginning {n : ℕ} (a : ℕ) (ha : a < 4*n+2) :
    ∃ k : Double n, pos a ∈ doubleEdge k := by
  by_cases h : a ≤ 2*n
  · exact ⟨⟨a,by omega⟩,mem_insert_self _ _⟩
  by_cases e : a = 4*n+1
  · refine ⟨⟨2*n,by omega⟩,?_⟩
    simp [doubleEdge,e]
  · refine ⟨⟨4*n-a,by omega⟩,?_⟩
    have hn : 4*n-a ≠ 2*n := by omega
    have he : 4*n-(4*n-a) = a := by omega
    simp [doubleEdge,hn,he]

theorem index_bound (u : Fin 2) (k : Fin n) :
    index u k ≤ 2*n ∧ index u k ≠ n := by
  unfold index
  split <;> omega

theorem index_of (j : ℕ) (hj : j ≤ 2*n) (hne : j ≠ n) :
    ∃ u : Fin 2, ∃ k : Fin n, index u k = j := by
  by_cases h : j < n
  · exact ⟨0,⟨j,h⟩,rfl⟩
  · exact ⟨1,⟨j-(n+1),by omega⟩,by simp [index]; omega⟩

/-- Every retained edge has one point of each parity. -/
theorem opposite {n : ℕ} (i : Fin 3) (u : Fin 2) (k : Fin n) :
    FourPattern.Opposite (oddEdge i u k) := by
  refine ⟨pos (low n i + index u k),mem_insert_self _ _,
    pos (high n i - index u k),mem_insert_of_mem (mem_singleton_self _),?_⟩
  intro eq
  have he := congrArg Fin.val eq
  rw [pos_parity,pos_parity] at he
  have hb := (index_bound u k).1
  fin_cases i <;> norm_num [low,high] at he <;> omega

theorem odd_positions (i : Fin 3) (a : ℕ)
    (ha : (low n i ≤ a ∧ a ≤ low n i+2*n ∧ a ≠ low n i+n) ∨
      (high n i-2*n ≤ a ∧ a ≤ high n i ∧ a ≠ high n i-n)) :
    ∃ u, ∃ k : Fin n, pos a ∈ oddEdge i u k := by
  rcases ha with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · obtain ⟨u,k,hk⟩ := index_of (n := n) (a-low n i) (by omega) (by omega)
    exact ⟨u,k,by simp [oddEdge,hk, Nat.add_sub_of_le h1]⟩
  · obtain ⟨u,k,hk⟩ := index_of (n := n) (high n i-a) (by omega) (by omega)
    have he : high n i - (high n i-a) = a := by omega
    exact ⟨u,k,by simp [oddEdge,hk,he]⟩

/-- The positions used by the translated classes cover each group. -/
theorem full {n : ℕ} (i : Fin 3) (x : Position n) :
    (∃ a, special a i = x) ∨ (∃ k, x ∈ doubleEdge k) ∨
    (∃ j, j ≠ i ∧ ∃ k, companion j k i = x) ∨
    (∃ u k, x ∈ oddEdge i u k) ∨ (∃ j, j ≠ i ∧ spare i j = x) := by
  have hx : x.val < 12*n+10 := x.isLt
  rw [← val_pos x]
  by_cases hh : x.val < 4*n+2
  · exact .inr (.inl (beginning _ hh))
  fin_cases i
  · by_cases ha : x.val = 5*n+2
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 9*n+5
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 12*n+8
    · exact .inl ⟨2,by rw [hc]; rfl⟩
    by_cases hd : x.val = 6*n+3
    · exact .inl ⟨3,by rw [hd]; rfl⟩
    by_cases he : x.val = 12*n+7
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [he]; rfl⟩)))
    by_cases hf : x.val = 12*n+9
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [hf]; rfl⟩)))
    by_cases hw0 : 6*n+4 ≤ x.val ∧ x.val ≤ 8*n+4
    · refine .inr (.inr (.inl ⟨1,by decide,⟨x.val-(6*n+4),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨2,by decide,⟨x.val-(10*n+6),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))
  · by_cases ha : x.val = 9*n+5
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 12*n+7
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 7*n+4
    · exact .inl ⟨2,by rw [hc]; rfl⟩
    by_cases hd : x.val = 4*n+2
    · exact .inl ⟨3,by rw [hd]; rfl⟩
    by_cases he : x.val = 12*n+8
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [he]; rfl⟩)))
    by_cases hf : x.val = 12*n+9
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [hf]; rfl⟩)))
    by_cases hw0 : 4*n+3 ≤ x.val ∧ x.val ≤ 6*n+3
    · refine .inr (.inr (.inl ⟨0,by decide,⟨x.val-(4*n+3),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨2,by decide,⟨12*n+6-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))
  · by_cases ha : x.val = 12*n+7
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 5*n+3
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 7*n+4
    · exact .inl ⟨2,by rw [hc]; rfl⟩
    by_cases hd : x.val = 4*n+2
    · exact .inl ⟨3,by rw [hd]; rfl⟩
    by_cases he : x.val = 12*n+8
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [he]; rfl⟩)))
    by_cases hf : x.val = 12*n+9
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [hf]; rfl⟩)))
    by_cases hw0 : 8*n+5 ≤ x.val ∧ x.val ≤ 10*n+5
    · refine .inr (.inr (.inl ⟨0,by decide,⟨10*n+5-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨1,by decide,⟨12*n+6-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))

end ParticleLoss.FourPositions
