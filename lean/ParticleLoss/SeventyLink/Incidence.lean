/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SeventyLink.Sizes
import Mathlib.Tactic

/-! # The increasing pairs and triples on 70 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SeventyLink
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 18000000 in
/-- The bounded pair scans check the prescribed rows. -/
theorem pairChecks : ∀ x, OrderedRows.pairTest color pairRow x = true := by
  decide +kernel

/-- Each increasing pair occurs in the indicated row as a two-point cell. -/
theorem pairs : ∀ x y, x < y → PairAt color x y (pairRow x y) := by
  exact fun x y h => OrderedRows.pairs color pairRow checked x (pairChecks x) y h

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart0 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨0 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart1 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨1 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart2 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨2 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart3 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨3 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart4 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨4 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart5 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨5 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart6 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨6 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart7 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨7 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart8 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨8 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart9 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨9 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart10 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨10 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart11 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨12 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart12 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨14 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart13 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨16 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart14 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨18 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart15 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨20 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart16 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨22 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart17 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨24 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart18 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨26 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart19 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨28 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart20 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨30 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart21 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨33 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart22 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨36 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart23 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨39 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart24 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨43 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart25 : ∀ j : Fin 5, OrderedRows.tripleTest color tripleRow (⟨47 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart26 : ∀ j : Fin 6, OrderedRows.tripleTest color tripleRow (⟨52 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart27 : ∀ j : Fin 12, OrderedRows.tripleTest color tripleRow (⟨58 + j.val, by omega⟩ : Fin 70) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- A bounded pair of scans suffices for each first point. -/
theorem tripleChecks : ∀ i : Fin 70, OrderedRows.tripleTest color tripleRow i = true := by
  intro i
  by_cases h18 : i.val < 18
  · by_cases h7 : i.val < 7
    · by_cases h3 : i.val < 3
      · by_cases h1 : i.val < 1
        · let j : Fin 1 := ⟨i.val - 0, by omega⟩
          have eq : i = (⟨0 + j.val, by omega⟩ : Fin 70) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart0 j
        by_cases h2 : i.val < 2
        · let j : Fin 1 := ⟨i.val - 1, by omega⟩
          have eq : i = (⟨1 + j.val, by omega⟩ : Fin 70) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart1 j
        let j : Fin 1 := ⟨i.val - 2, by omega⟩
        have eq : i = (⟨2 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart2 j
      by_cases h5 : i.val < 5
      · by_cases h4 : i.val < 4
        · let j : Fin 1 := ⟨i.val - 3, by omega⟩
          have eq : i = (⟨3 + j.val, by omega⟩ : Fin 70) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart3 j
        let j : Fin 1 := ⟨i.val - 4, by omega⟩
        have eq : i = (⟨4 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart4 j
      by_cases h6 : i.val < 6
      · let j : Fin 1 := ⟨i.val - 5, by omega⟩
        have eq : i = (⟨5 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart5 j
      let j : Fin 1 := ⟨i.val - 6, by omega⟩
      have eq : i = (⟨6 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart6 j
    by_cases h10 : i.val < 10
    · by_cases h8 : i.val < 8
      · let j : Fin 1 := ⟨i.val - 7, by omega⟩
        have eq : i = (⟨7 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart7 j
      by_cases h9 : i.val < 9
      · let j : Fin 1 := ⟨i.val - 8, by omega⟩
        have eq : i = (⟨8 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart8 j
      let j : Fin 1 := ⟨i.val - 9, by omega⟩
      have eq : i = (⟨9 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart9 j
    by_cases h14 : i.val < 14
    · by_cases h12 : i.val < 12
      · let j : Fin 2 := ⟨i.val - 10, by omega⟩
        have eq : i = (⟨10 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart10 j
      let j : Fin 2 := ⟨i.val - 12, by omega⟩
      have eq : i = (⟨12 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart11 j
    by_cases h16 : i.val < 16
    · let j : Fin 2 := ⟨i.val - 14, by omega⟩
      have eq : i = (⟨14 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart12 j
    let j : Fin 2 := ⟨i.val - 16, by omega⟩
    have eq : i = (⟨16 + j.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart13 j
  by_cases h33 : i.val < 33
  · by_cases h24 : i.val < 24
    · by_cases h20 : i.val < 20
      · let j : Fin 2 := ⟨i.val - 18, by omega⟩
        have eq : i = (⟨18 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart14 j
      by_cases h22 : i.val < 22
      · let j : Fin 2 := ⟨i.val - 20, by omega⟩
        have eq : i = (⟨20 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart15 j
      let j : Fin 2 := ⟨i.val - 22, by omega⟩
      have eq : i = (⟨22 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart16 j
    by_cases h28 : i.val < 28
    · by_cases h26 : i.val < 26
      · let j : Fin 2 := ⟨i.val - 24, by omega⟩
        have eq : i = (⟨24 + j.val, by omega⟩ : Fin 70) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart17 j
      let j : Fin 2 := ⟨i.val - 26, by omega⟩
      have eq : i = (⟨26 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart18 j
    by_cases h30 : i.val < 30
    · let j : Fin 2 := ⟨i.val - 28, by omega⟩
      have eq : i = (⟨28 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart19 j
    let j : Fin 3 := ⟨i.val - 30, by omega⟩
    have eq : i = (⟨30 + j.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart20 j
  by_cases h43 : i.val < 43
  · by_cases h36 : i.val < 36
    · let j : Fin 3 := ⟨i.val - 33, by omega⟩
      have eq : i = (⟨33 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart21 j
    by_cases h39 : i.val < 39
    · let j : Fin 3 := ⟨i.val - 36, by omega⟩
      have eq : i = (⟨36 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart22 j
    let j : Fin 4 := ⟨i.val - 39, by omega⟩
    have eq : i = (⟨39 + j.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart23 j
  by_cases h52 : i.val < 52
  · by_cases h47 : i.val < 47
    · let j : Fin 4 := ⟨i.val - 43, by omega⟩
      have eq : i = (⟨43 + j.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart24 j
    let j : Fin 5 := ⟨i.val - 47, by omega⟩
    have eq : i = (⟨47 + j.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart25 j
  by_cases h58 : i.val < 58
  · let j : Fin 6 := ⟨i.val - 52, by omega⟩
    have eq : i = (⟨52 + j.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart26 j
  let j : Fin 12 := ⟨i.val - 58, by omega⟩
  have eq : i = (⟨58 + j.val, by omega⟩ : Fin 70) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact tripleChecksPart27 j

/-- Each increasing triple occurs in the indicated row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  exact fun x => (OrderedRows.triples color tripleRow x).mp (tripleChecks x)

end ParticleLoss.SeventyLink
