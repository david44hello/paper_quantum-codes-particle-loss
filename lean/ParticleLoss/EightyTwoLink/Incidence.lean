/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightyTwoLink.Sizes
import Mathlib.Tactic

/-! # The increasing pairs and triples on 82 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EightyTwoLink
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
private theorem tripleChecksPart0 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨0 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart1 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨1 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart2 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨2 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart3 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨3 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart4 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨4 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart5 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨5 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart6 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨6 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart7 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨7 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart8 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨8 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart9 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨9 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart10 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨10 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart11 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨11 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart12 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨12 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart13 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨13 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart14 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨14 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart15 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨15 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart16 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨16 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart17 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨17 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart18 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨18 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart19 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨19 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart20 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨20 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart21 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨21 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart22 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨22 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart23 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨23 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart24 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨24 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart25 : ∀ j : Fin 1, OrderedRows.tripleTest color tripleRow (⟨25 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart26 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨26 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart27 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨28 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart28 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨30 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart29 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨32 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart30 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨34 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart31 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨36 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart32 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨38 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart33 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨40 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart34 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨42 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart35 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨44 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart36 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨46 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart37 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨48 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart38 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨51 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart39 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨54 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart40 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨57 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart41 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨61 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart42 : ∀ j : Fin 5, OrderedRows.tripleTest color tripleRow (⟨65 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart43 : ∀ j : Fin 6, OrderedRows.tripleTest color tripleRow (⟨70 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem tripleChecksPart44 : ∀ j : Fin 6, OrderedRows.tripleTest color tripleRow (⟨76 + j.val, by omega⟩ : Fin 82) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- A bounded pair of scans suffices for each first point. -/
theorem tripleChecks : ∀ i : Fin 82, OrderedRows.tripleTest color tripleRow i = true := by
  intro i
  by_cases h22 : i.val < 22
  · by_cases h11 : i.val < 11
    · by_cases h5 : i.val < 5
      · by_cases h2 : i.val < 2
        · by_cases h1 : i.val < 1
          · let j : Fin 1 := ⟨i.val - 0, by omega⟩
            have eq : i = (⟨0 + j.val, by omega⟩ : Fin 82) := by
              apply Fin.ext
              dsimp [j]
              omega
            rw [eq]
            exact tripleChecksPart0 j
          let j : Fin 1 := ⟨i.val - 1, by omega⟩
          have eq : i = (⟨1 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart1 j
        by_cases h3 : i.val < 3
        · let j : Fin 1 := ⟨i.val - 2, by omega⟩
          have eq : i = (⟨2 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart2 j
        by_cases h4 : i.val < 4
        · let j : Fin 1 := ⟨i.val - 3, by omega⟩
          have eq : i = (⟨3 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart3 j
        let j : Fin 1 := ⟨i.val - 4, by omega⟩
        have eq : i = (⟨4 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart4 j
      by_cases h8 : i.val < 8
      · by_cases h6 : i.val < 6
        · let j : Fin 1 := ⟨i.val - 5, by omega⟩
          have eq : i = (⟨5 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart5 j
        by_cases h7 : i.val < 7
        · let j : Fin 1 := ⟨i.val - 6, by omega⟩
          have eq : i = (⟨6 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart6 j
        let j : Fin 1 := ⟨i.val - 7, by omega⟩
        have eq : i = (⟨7 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart7 j
      by_cases h9 : i.val < 9
      · let j : Fin 1 := ⟨i.val - 8, by omega⟩
        have eq : i = (⟨8 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart8 j
      by_cases h10 : i.val < 10
      · let j : Fin 1 := ⟨i.val - 9, by omega⟩
        have eq : i = (⟨9 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart9 j
      let j : Fin 1 := ⟨i.val - 10, by omega⟩
      have eq : i = (⟨10 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart10 j
    by_cases h16 : i.val < 16
    · by_cases h13 : i.val < 13
      · by_cases h12 : i.val < 12
        · let j : Fin 1 := ⟨i.val - 11, by omega⟩
          have eq : i = (⟨11 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart11 j
        let j : Fin 1 := ⟨i.val - 12, by omega⟩
        have eq : i = (⟨12 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart12 j
      by_cases h14 : i.val < 14
      · let j : Fin 1 := ⟨i.val - 13, by omega⟩
        have eq : i = (⟨13 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart13 j
      by_cases h15 : i.val < 15
      · let j : Fin 1 := ⟨i.val - 14, by omega⟩
        have eq : i = (⟨14 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart14 j
      let j : Fin 1 := ⟨i.val - 15, by omega⟩
      have eq : i = (⟨15 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart15 j
    by_cases h19 : i.val < 19
    · by_cases h17 : i.val < 17
      · let j : Fin 1 := ⟨i.val - 16, by omega⟩
        have eq : i = (⟨16 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart16 j
      by_cases h18 : i.val < 18
      · let j : Fin 1 := ⟨i.val - 17, by omega⟩
        have eq : i = (⟨17 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart17 j
      let j : Fin 1 := ⟨i.val - 18, by omega⟩
      have eq : i = (⟨18 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart18 j
    by_cases h20 : i.val < 20
    · let j : Fin 1 := ⟨i.val - 19, by omega⟩
      have eq : i = (⟨19 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart19 j
    by_cases h21 : i.val < 21
    · let j : Fin 1 := ⟨i.val - 20, by omega⟩
      have eq : i = (⟨20 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart20 j
    let j : Fin 1 := ⟨i.val - 21, by omega⟩
    have eq : i = (⟨21 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart21 j
  by_cases h40 : i.val < 40
  · by_cases h28 : i.val < 28
    · by_cases h24 : i.val < 24
      · by_cases h23 : i.val < 23
        · let j : Fin 1 := ⟨i.val - 22, by omega⟩
          have eq : i = (⟨22 + j.val, by omega⟩ : Fin 82) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact tripleChecksPart22 j
        let j : Fin 1 := ⟨i.val - 23, by omega⟩
        have eq : i = (⟨23 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart23 j
      by_cases h25 : i.val < 25
      · let j : Fin 1 := ⟨i.val - 24, by omega⟩
        have eq : i = (⟨24 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart24 j
      by_cases h26 : i.val < 26
      · let j : Fin 1 := ⟨i.val - 25, by omega⟩
        have eq : i = (⟨25 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart25 j
      let j : Fin 2 := ⟨i.val - 26, by omega⟩
      have eq : i = (⟨26 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart26 j
    by_cases h34 : i.val < 34
    · by_cases h30 : i.val < 30
      · let j : Fin 2 := ⟨i.val - 28, by omega⟩
        have eq : i = (⟨28 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart27 j
      by_cases h32 : i.val < 32
      · let j : Fin 2 := ⟨i.val - 30, by omega⟩
        have eq : i = (⟨30 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart28 j
      let j : Fin 2 := ⟨i.val - 32, by omega⟩
      have eq : i = (⟨32 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart29 j
    by_cases h36 : i.val < 36
    · let j : Fin 2 := ⟨i.val - 34, by omega⟩
      have eq : i = (⟨34 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart30 j
    by_cases h38 : i.val < 38
    · let j : Fin 2 := ⟨i.val - 36, by omega⟩
      have eq : i = (⟨36 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart31 j
    let j : Fin 2 := ⟨i.val - 38, by omega⟩
    have eq : i = (⟨38 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart32 j
  by_cases h54 : i.val < 54
  · by_cases h46 : i.val < 46
    · by_cases h42 : i.val < 42
      · let j : Fin 2 := ⟨i.val - 40, by omega⟩
        have eq : i = (⟨40 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart33 j
      by_cases h44 : i.val < 44
      · let j : Fin 2 := ⟨i.val - 42, by omega⟩
        have eq : i = (⟨42 + j.val, by omega⟩ : Fin 82) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact tripleChecksPart34 j
      let j : Fin 2 := ⟨i.val - 44, by omega⟩
      have eq : i = (⟨44 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart35 j
    by_cases h48 : i.val < 48
    · let j : Fin 2 := ⟨i.val - 46, by omega⟩
      have eq : i = (⟨46 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart36 j
    by_cases h51 : i.val < 51
    · let j : Fin 3 := ⟨i.val - 48, by omega⟩
      have eq : i = (⟨48 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart37 j
    let j : Fin 3 := ⟨i.val - 51, by omega⟩
    have eq : i = (⟨51 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart38 j
  by_cases h65 : i.val < 65
  · by_cases h57 : i.val < 57
    · let j : Fin 3 := ⟨i.val - 54, by omega⟩
      have eq : i = (⟨54 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart39 j
    by_cases h61 : i.val < 61
    · let j : Fin 4 := ⟨i.val - 57, by omega⟩
      have eq : i = (⟨57 + j.val, by omega⟩ : Fin 82) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact tripleChecksPart40 j
    let j : Fin 4 := ⟨i.val - 61, by omega⟩
    have eq : i = (⟨61 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart41 j
  by_cases h70 : i.val < 70
  · let j : Fin 5 := ⟨i.val - 65, by omega⟩
    have eq : i = (⟨65 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart42 j
  by_cases h76 : i.val < 76
  · let j : Fin 6 := ⟨i.val - 70, by omega⟩
    have eq : i = (⟨70 + j.val, by omega⟩ : Fin 82) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart43 j
  let j : Fin 6 := ⟨i.val - 76, by omega⟩
  have eq : i = (⟨76 + j.val, by omega⟩ : Fin 82) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact tripleChecksPart44 j

/-- Each increasing triple occurs in the indicated row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  exact fun x => (OrderedRows.triples color tripleRow x).mp (tripleChecks x)

end ParticleLoss.EightyTwoLink
