/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SeventyLink.Model
public import ParticleLoss.MatchedFifty.Statements
import Mathlib.Tactic

/-! # Checking all cells on 70 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SeventyLink
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 20000000 in
private theorem checkedPart0 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨0 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart1 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨30 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart2 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨60 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart3 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨90 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart4 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨120 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart5 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨150 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart6 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨180 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart7 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨210 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart8 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨240 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart9 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨270 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart10 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨300 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart11 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨330 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart12 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨360 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart13 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨390 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart14 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨420 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart15 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨450 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart16 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨480 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart17 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨510 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart18 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨540 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart19 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨570 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart20 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨600 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart21 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨630 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart22 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨660 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart23 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨690 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart24 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨720 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart25 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨750 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart26 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨780 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart27 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨810 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart28 : ∀ j : Fin 11, ∀ x, CellWord.check color (⟨840 + j.val, by omega⟩ : Fin 851) x = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The listed members describe the full cell of every point. -/
theorem checked : ∀ i x, CellWord.check color i x = true := by
  intro i
  by_cases h420 : i.val < 420
  · by_cases h210 : i.val < 210
    · by_cases h90 : i.val < 90
      · by_cases h30 : i.val < 30
        · let j : Fin 30 := ⟨i.val - 0, by omega⟩
          have eq : i = (⟨0 + j.val, by omega⟩ : Fin 851) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart0 j
        by_cases h60 : i.val < 60
        · let j : Fin 30 := ⟨i.val - 30, by omega⟩
          have eq : i = (⟨30 + j.val, by omega⟩ : Fin 851) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart1 j
        let j : Fin 30 := ⟨i.val - 60, by omega⟩
        have eq : i = (⟨60 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart2 j
      by_cases h150 : i.val < 150
      · by_cases h120 : i.val < 120
        · let j : Fin 30 := ⟨i.val - 90, by omega⟩
          have eq : i = (⟨90 + j.val, by omega⟩ : Fin 851) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart3 j
        let j : Fin 30 := ⟨i.val - 120, by omega⟩
        have eq : i = (⟨120 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart4 j
      by_cases h180 : i.val < 180
      · let j : Fin 30 := ⟨i.val - 150, by omega⟩
        have eq : i = (⟨150 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart5 j
      let j : Fin 30 := ⟨i.val - 180, by omega⟩
      have eq : i = (⟨180 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart6 j
    by_cases h300 : i.val < 300
    · by_cases h240 : i.val < 240
      · let j : Fin 30 := ⟨i.val - 210, by omega⟩
        have eq : i = (⟨210 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart7 j
      by_cases h270 : i.val < 270
      · let j : Fin 30 := ⟨i.val - 240, by omega⟩
        have eq : i = (⟨240 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart8 j
      let j : Fin 30 := ⟨i.val - 270, by omega⟩
      have eq : i = (⟨270 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart9 j
    by_cases h360 : i.val < 360
    · by_cases h330 : i.val < 330
      · let j : Fin 30 := ⟨i.val - 300, by omega⟩
        have eq : i = (⟨300 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart10 j
      let j : Fin 30 := ⟨i.val - 330, by omega⟩
      have eq : i = (⟨330 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart11 j
    by_cases h390 : i.val < 390
    · let j : Fin 30 := ⟨i.val - 360, by omega⟩
      have eq : i = (⟨360 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart12 j
    let j : Fin 30 := ⟨i.val - 390, by omega⟩
    have eq : i = (⟨390 + j.val, by omega⟩ : Fin 851) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart13 j
  by_cases h630 : i.val < 630
  · by_cases h510 : i.val < 510
    · by_cases h450 : i.val < 450
      · let j : Fin 30 := ⟨i.val - 420, by omega⟩
        have eq : i = (⟨420 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart14 j
      by_cases h480 : i.val < 480
      · let j : Fin 30 := ⟨i.val - 450, by omega⟩
        have eq : i = (⟨450 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart15 j
      let j : Fin 30 := ⟨i.val - 480, by omega⟩
      have eq : i = (⟨480 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart16 j
    by_cases h570 : i.val < 570
    · by_cases h540 : i.val < 540
      · let j : Fin 30 := ⟨i.val - 510, by omega⟩
        have eq : i = (⟨510 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart17 j
      let j : Fin 30 := ⟨i.val - 540, by omega⟩
      have eq : i = (⟨540 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart18 j
    by_cases h600 : i.val < 600
    · let j : Fin 30 := ⟨i.val - 570, by omega⟩
      have eq : i = (⟨570 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart19 j
    let j : Fin 30 := ⟨i.val - 600, by omega⟩
    have eq : i = (⟨600 + j.val, by omega⟩ : Fin 851) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart20 j
  by_cases h750 : i.val < 750
  · by_cases h690 : i.val < 690
    · by_cases h660 : i.val < 660
      · let j : Fin 30 := ⟨i.val - 630, by omega⟩
        have eq : i = (⟨630 + j.val, by omega⟩ : Fin 851) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart21 j
      let j : Fin 30 := ⟨i.val - 660, by omega⟩
      have eq : i = (⟨660 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart22 j
    by_cases h720 : i.val < 720
    · let j : Fin 30 := ⟨i.val - 690, by omega⟩
      have eq : i = (⟨690 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart23 j
    let j : Fin 30 := ⟨i.val - 720, by omega⟩
    have eq : i = (⟨720 + j.val, by omega⟩ : Fin 851) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart24 j
  by_cases h810 : i.val < 810
  · by_cases h780 : i.val < 780
    · let j : Fin 30 := ⟨i.val - 750, by omega⟩
      have eq : i = (⟨750 + j.val, by omega⟩ : Fin 851) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart25 j
    let j : Fin 30 := ⟨i.val - 780, by omega⟩
    have eq : i = (⟨780 + j.val, by omega⟩ : Fin 851) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart26 j
  by_cases h840 : i.val < 840
  · let j : Fin 30 := ⟨i.val - 810, by omega⟩
    have eq : i = (⟨810 + j.val, by omega⟩ : Fin 851) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart27 j
  let j : Fin 11 := ⟨i.val - 840, by omega⟩
  have eq : i = (⟨840 + j.val, by omega⟩ : Fin 851) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact checkedPart28 j

end ParticleLoss.SeventyLink
