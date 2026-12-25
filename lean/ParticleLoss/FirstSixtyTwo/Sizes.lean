/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FirstSixtyTwo.Model
public import ParticleLoss.MatchedFifty.Statements
import Mathlib.Tactic

/-! # Checking all cells on 62 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FirstSixtyTwo
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 20000000 in
private theorem checkedPart0 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨0 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart1 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨40 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart2 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨80 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart3 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨120 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart4 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨160 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart5 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨200 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart6 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨240 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart7 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨280 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart8 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨320 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart9 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨360 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart10 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨400 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart11 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨440 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart12 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨480 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart13 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨520 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart14 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨560 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart15 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨600 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart16 : ∀ j : Fin 31, ∀ x, CellWord.check color (⟨640 + j.val, by omega⟩ : Fin 671) x = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The listed members describe the full cell of every point. -/
theorem checked : ∀ i x, CellWord.check color i x = true := by
  intro i
  by_cases h320 : i.val < 320
  · by_cases h160 : i.val < 160
    · by_cases h80 : i.val < 80
      · by_cases h40 : i.val < 40
        · let j : Fin 40 := ⟨i.val - 0, by omega⟩
          have eq : i = (⟨0 + j.val, by omega⟩ : Fin 671) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart0 j
        let j : Fin 40 := ⟨i.val - 40, by omega⟩
        have eq : i = (⟨40 + j.val, by omega⟩ : Fin 671) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart1 j
      by_cases h120 : i.val < 120
      · let j : Fin 40 := ⟨i.val - 80, by omega⟩
        have eq : i = (⟨80 + j.val, by omega⟩ : Fin 671) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart2 j
      let j : Fin 40 := ⟨i.val - 120, by omega⟩
      have eq : i = (⟨120 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart3 j
    by_cases h240 : i.val < 240
    · by_cases h200 : i.val < 200
      · let j : Fin 40 := ⟨i.val - 160, by omega⟩
        have eq : i = (⟨160 + j.val, by omega⟩ : Fin 671) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart4 j
      let j : Fin 40 := ⟨i.val - 200, by omega⟩
      have eq : i = (⟨200 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart5 j
    by_cases h280 : i.val < 280
    · let j : Fin 40 := ⟨i.val - 240, by omega⟩
      have eq : i = (⟨240 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart6 j
    let j : Fin 40 := ⟨i.val - 280, by omega⟩
    have eq : i = (⟨280 + j.val, by omega⟩ : Fin 671) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart7 j
  by_cases h480 : i.val < 480
  · by_cases h400 : i.val < 400
    · by_cases h360 : i.val < 360
      · let j : Fin 40 := ⟨i.val - 320, by omega⟩
        have eq : i = (⟨320 + j.val, by omega⟩ : Fin 671) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart8 j
      let j : Fin 40 := ⟨i.val - 360, by omega⟩
      have eq : i = (⟨360 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart9 j
    by_cases h440 : i.val < 440
    · let j : Fin 40 := ⟨i.val - 400, by omega⟩
      have eq : i = (⟨400 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart10 j
    let j : Fin 40 := ⟨i.val - 440, by omega⟩
    have eq : i = (⟨440 + j.val, by omega⟩ : Fin 671) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart11 j
  by_cases h560 : i.val < 560
  · by_cases h520 : i.val < 520
    · let j : Fin 40 := ⟨i.val - 480, by omega⟩
      have eq : i = (⟨480 + j.val, by omega⟩ : Fin 671) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart12 j
    let j : Fin 40 := ⟨i.val - 520, by omega⟩
    have eq : i = (⟨520 + j.val, by omega⟩ : Fin 671) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart13 j
  by_cases h600 : i.val < 600
  · let j : Fin 40 := ⟨i.val - 560, by omega⟩
    have eq : i = (⟨560 + j.val, by omega⟩ : Fin 671) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart14 j
  by_cases h640 : i.val < 640
  · let j : Fin 40 := ⟨i.val - 600, by omega⟩
    have eq : i = (⟨600 + j.val, by omega⟩ : Fin 671) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart15 j
  let j : Fin 31 := ⟨i.val - 640, by omega⟩
  have eq : i = (⟨640 + j.val, by omega⟩ : Fin 671) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact checkedPart16 j

end ParticleLoss.FirstSixtyTwo
