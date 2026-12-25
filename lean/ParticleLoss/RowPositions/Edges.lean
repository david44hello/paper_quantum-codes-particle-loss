/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPositions.Model
public import ParticleLoss.RowPattern.Statements
import Mathlib.Tactic

/-! # The starting segment and the odd edges -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPositions
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

theorem val_pos (x : Position n) : pos x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem pos_add (a b : ℕ) : pos (n := n) (a+b) = pos a + pos b := by
  apply Fin.ext
  exact Nat.add_mod a b (width n)

theorem pos_cycle (a : ℕ) : pos (n := n) (a+width n) = pos a := by
  exact Fin.ext (Nat.add_mod_right _ _)

theorem pos_parity (a : ℕ) : (parity (pos (n := n) a)).val = a % 2 :=
  Nat.mod_mod_of_dvd _ (show 2 ∣ width n from ⟨6*n+4,by unfold width; omega⟩)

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
    ShiftParity.Opposite (oddEdge i u k) := by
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

end ParticleLoss.RowPositions
