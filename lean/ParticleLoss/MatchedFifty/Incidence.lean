/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MatchedFifty.Sizes
import Mathlib.Tactic

/-! # Checking the pair and triple witnesses on fifty points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MatchedFifty
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 18000000 in
/-- The bounded pair scans check the prescribed rows. -/
theorem pairChecks : ∀ x, OrderedRows.pairTest color pairRow x = true := by
  decide +kernel

/-- Every increasing pair occurs in its specified row as a two-point cell. -/
theorem pairs : ∀ x y, x < y → PairAt color x y (pairRow x y) := by
  exact fun x y h => OrderedRows.pairs color pairRow checked x (pairChecks x) y h

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart0 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨0 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart1 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨2 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart2 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨4 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart3 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨6 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart4 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨8 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart5 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨11 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart6 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨14 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart7 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨17 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart8 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨20 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart9 : ∀ j : Fin 5, OrderedRows.tripleTest color tripleRow (⟨24 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart10 : ∀ j : Fin 7, OrderedRows.tripleTest color tripleRow (⟨29 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart11 : ∀ j : Fin 14, OrderedRows.tripleTest color tripleRow (⟨36 + j.val, by omega⟩ : Fin 50) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- A bounded pair of scans suffices for each first point. -/
theorem tripleChecks : ∀ i : Fin 50, OrderedRows.tripleTest color tripleRow i = true := by
  intro i
  by_cases h14 : i.val < 14
  · by_cases h6 : i.val < 6
    · by_cases h2 : i.val < 2
      · let j : Fin 2 := ⟨i.val - 0, by omega⟩
        have eq : i = (⟨0 + j.val, by omega⟩ : Fin 50) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart0 j
      by_cases h4 : i.val < 4
      · let j : Fin 2 := ⟨i.val - 2, by omega⟩
        have eq : i = (⟨2 + j.val, by omega⟩ : Fin 50) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart1 j
      let j : Fin 2 := ⟨i.val - 4, by omega⟩
      have eq : i = (⟨4 + j.val, by omega⟩ : Fin 50) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart2 j
    by_cases h8 : i.val < 8
    · let j : Fin 2 := ⟨i.val - 6, by omega⟩
      have eq : i = (⟨6 + j.val, by omega⟩ : Fin 50) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart3 j
    by_cases h11 : i.val < 11
    · let j : Fin 3 := ⟨i.val - 8, by omega⟩
      have eq : i = (⟨8 + j.val, by omega⟩ : Fin 50) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart4 j
    let j : Fin 3 := ⟨i.val - 11, by omega⟩
    have eq : i = (⟨11 + j.val, by omega⟩ : Fin 50) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart5 j
  by_cases h24 : i.val < 24
  · by_cases h17 : i.val < 17
    · let j : Fin 3 := ⟨i.val - 14, by omega⟩
      have eq : i = (⟨14 + j.val, by omega⟩ : Fin 50) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart6 j
    by_cases h20 : i.val < 20
    · let j : Fin 3 := ⟨i.val - 17, by omega⟩
      have eq : i = (⟨17 + j.val, by omega⟩ : Fin 50) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart7 j
    let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : i = (⟨20 + j.val, by omega⟩ : Fin 50) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart8 j
  by_cases h29 : i.val < 29
  · let j : Fin 5 := ⟨i.val - 24, by omega⟩
    have eq : i = (⟨24 + j.val, by omega⟩ : Fin 50) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart9 j
  by_cases h36 : i.val < 36
  · let j : Fin 7 := ⟨i.val - 29, by omega⟩
    have eq : i = (⟨29 + j.val, by omega⟩ : Fin 50) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart10 j
  let j : Fin 14 := ⟨i.val - 36, by omega⟩
  have eq : i = (⟨36 + j.val, by omega⟩ : Fin 50) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact tripleChecksPart11 j

/-- Every increasing triple occurs in its specified row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  exact fun x => (OrderedRows.triples color tripleRow x).mp (tripleChecks x)

end ParticleLoss.MatchedFifty
