/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NinetyFourLink.Model
public import ParticleLoss.MatchedFifty.Statements
import Mathlib.Tactic

/-! # Checking all cells on 94 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NinetyFourLink
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 20000000 in
private theorem checkedPart0 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨0 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart1 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨30 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart2 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨60 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart3 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨90 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart4 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨120 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart5 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨150 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart6 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨180 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart7 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨210 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart8 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨240 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart9 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨270 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart10 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨300 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart11 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨330 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart12 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨360 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart13 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨390 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart14 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨420 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart15 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨450 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart16 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨480 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart17 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨510 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart18 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨540 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart19 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨570 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart20 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨600 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart21 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨630 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart22 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨660 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart23 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨690 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart24 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨720 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart25 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨750 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart26 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨780 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart27 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨810 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart28 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨840 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart29 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨870 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart30 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨900 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart31 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨930 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart32 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨960 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart33 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨990 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart34 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1020 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart35 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1050 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart36 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1080 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart37 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1110 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart38 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1140 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart39 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1170 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart40 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1200 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart41 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1230 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart42 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1260 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart43 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1290 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart44 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1320 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart45 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1350 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart46 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1380 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart47 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1410 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart48 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1440 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart49 : ∀ j : Fin 30, ∀ x, CellWord.check color (⟨1470 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart50 : ∀ j : Fin 19, ∀ x, CellWord.check color (⟨1500 + j.val, by omega⟩ : Fin 1519) x = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The listed members describe the full cell of every point. -/
theorem checked : ∀ i x, CellWord.check color i x = true := by
  intro i
  by_cases h750 : i.val < 750
  · by_cases h360 : i.val < 360
    · by_cases h180 : i.val < 180
      · by_cases h90 : i.val < 90
        · by_cases h30 : i.val < 30
          · let j : Fin 30 := ⟨i.val - 0, by omega⟩
            have eq : i = (⟨0 + j.val, by omega⟩ : Fin 1519) := by
              apply Fin.ext
              dsimp [j]
              omega
            rw [eq]
            exact checkedPart0 j
          by_cases h60 : i.val < 60
          · let j : Fin 30 := ⟨i.val - 30, by omega⟩
            have eq : i = (⟨30 + j.val, by omega⟩ : Fin 1519) := by
              apply Fin.ext
              dsimp [j]
              omega
            rw [eq]
            exact checkedPart1 j
          let j : Fin 30 := ⟨i.val - 60, by omega⟩
          have eq : i = (⟨60 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart2 j
        by_cases h120 : i.val < 120
        · let j : Fin 30 := ⟨i.val - 90, by omega⟩
          have eq : i = (⟨90 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart3 j
        by_cases h150 : i.val < 150
        · let j : Fin 30 := ⟨i.val - 120, by omega⟩
          have eq : i = (⟨120 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart4 j
        let j : Fin 30 := ⟨i.val - 150, by omega⟩
        have eq : i = (⟨150 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart5 j
      by_cases h270 : i.val < 270
      · by_cases h210 : i.val < 210
        · let j : Fin 30 := ⟨i.val - 180, by omega⟩
          have eq : i = (⟨180 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart6 j
        by_cases h240 : i.val < 240
        · let j : Fin 30 := ⟨i.val - 210, by omega⟩
          have eq : i = (⟨210 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart7 j
        let j : Fin 30 := ⟨i.val - 240, by omega⟩
        have eq : i = (⟨240 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart8 j
      by_cases h300 : i.val < 300
      · let j : Fin 30 := ⟨i.val - 270, by omega⟩
        have eq : i = (⟨270 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart9 j
      by_cases h330 : i.val < 330
      · let j : Fin 30 := ⟨i.val - 300, by omega⟩
        have eq : i = (⟨300 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart10 j
      let j : Fin 30 := ⟨i.val - 330, by omega⟩
      have eq : i = (⟨330 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart11 j
    by_cases h540 : i.val < 540
    · by_cases h450 : i.val < 450
      · by_cases h390 : i.val < 390
        · let j : Fin 30 := ⟨i.val - 360, by omega⟩
          have eq : i = (⟨360 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart12 j
        by_cases h420 : i.val < 420
        · let j : Fin 30 := ⟨i.val - 390, by omega⟩
          have eq : i = (⟨390 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart13 j
        let j : Fin 30 := ⟨i.val - 420, by omega⟩
        have eq : i = (⟨420 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart14 j
      by_cases h480 : i.val < 480
      · let j : Fin 30 := ⟨i.val - 450, by omega⟩
        have eq : i = (⟨450 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart15 j
      by_cases h510 : i.val < 510
      · let j : Fin 30 := ⟨i.val - 480, by omega⟩
        have eq : i = (⟨480 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart16 j
      let j : Fin 30 := ⟨i.val - 510, by omega⟩
      have eq : i = (⟨510 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart17 j
    by_cases h630 : i.val < 630
    · by_cases h570 : i.val < 570
      · let j : Fin 30 := ⟨i.val - 540, by omega⟩
        have eq : i = (⟨540 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart18 j
      by_cases h600 : i.val < 600
      · let j : Fin 30 := ⟨i.val - 570, by omega⟩
        have eq : i = (⟨570 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart19 j
      let j : Fin 30 := ⟨i.val - 600, by omega⟩
      have eq : i = (⟨600 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart20 j
    by_cases h690 : i.val < 690
    · by_cases h660 : i.val < 660
      · let j : Fin 30 := ⟨i.val - 630, by omega⟩
        have eq : i = (⟨630 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart21 j
      let j : Fin 30 := ⟨i.val - 660, by omega⟩
      have eq : i = (⟨660 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart22 j
    by_cases h720 : i.val < 720
    · let j : Fin 30 := ⟨i.val - 690, by omega⟩
      have eq : i = (⟨690 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart23 j
    let j : Fin 30 := ⟨i.val - 720, by omega⟩
    have eq : i = (⟨720 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart24 j
  by_cases h1140 : i.val < 1140
  · by_cases h930 : i.val < 930
    · by_cases h840 : i.val < 840
      · by_cases h780 : i.val < 780
        · let j : Fin 30 := ⟨i.val - 750, by omega⟩
          have eq : i = (⟨750 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart25 j
        by_cases h810 : i.val < 810
        · let j : Fin 30 := ⟨i.val - 780, by omega⟩
          have eq : i = (⟨780 + j.val, by omega⟩ : Fin 1519) := by
            apply Fin.ext
            dsimp [j]
            omega
          rw [eq]
          exact checkedPart26 j
        let j : Fin 30 := ⟨i.val - 810, by omega⟩
        have eq : i = (⟨810 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart27 j
      by_cases h870 : i.val < 870
      · let j : Fin 30 := ⟨i.val - 840, by omega⟩
        have eq : i = (⟨840 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart28 j
      by_cases h900 : i.val < 900
      · let j : Fin 30 := ⟨i.val - 870, by omega⟩
        have eq : i = (⟨870 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart29 j
      let j : Fin 30 := ⟨i.val - 900, by omega⟩
      have eq : i = (⟨900 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart30 j
    by_cases h1020 : i.val < 1020
    · by_cases h960 : i.val < 960
      · let j : Fin 30 := ⟨i.val - 930, by omega⟩
        have eq : i = (⟨930 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart31 j
      by_cases h990 : i.val < 990
      · let j : Fin 30 := ⟨i.val - 960, by omega⟩
        have eq : i = (⟨960 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart32 j
      let j : Fin 30 := ⟨i.val - 990, by omega⟩
      have eq : i = (⟨990 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart33 j
    by_cases h1080 : i.val < 1080
    · by_cases h1050 : i.val < 1050
      · let j : Fin 30 := ⟨i.val - 1020, by omega⟩
        have eq : i = (⟨1020 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart34 j
      let j : Fin 30 := ⟨i.val - 1050, by omega⟩
      have eq : i = (⟨1050 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart35 j
    by_cases h1110 : i.val < 1110
    · let j : Fin 30 := ⟨i.val - 1080, by omega⟩
      have eq : i = (⟨1080 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart36 j
    let j : Fin 30 := ⟨i.val - 1110, by omega⟩
    have eq : i = (⟨1110 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart37 j
  by_cases h1320 : i.val < 1320
  · by_cases h1230 : i.val < 1230
    · by_cases h1170 : i.val < 1170
      · let j : Fin 30 := ⟨i.val - 1140, by omega⟩
        have eq : i = (⟨1140 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart38 j
      by_cases h1200 : i.val < 1200
      · let j : Fin 30 := ⟨i.val - 1170, by omega⟩
        have eq : i = (⟨1170 + j.val, by omega⟩ : Fin 1519) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart39 j
      let j : Fin 30 := ⟨i.val - 1200, by omega⟩
      have eq : i = (⟨1200 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart40 j
    by_cases h1260 : i.val < 1260
    · let j : Fin 30 := ⟨i.val - 1230, by omega⟩
      have eq : i = (⟨1230 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart41 j
    by_cases h1290 : i.val < 1290
    · let j : Fin 30 := ⟨i.val - 1260, by omega⟩
      have eq : i = (⟨1260 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart42 j
    let j : Fin 30 := ⟨i.val - 1290, by omega⟩
    have eq : i = (⟨1290 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart43 j
  by_cases h1410 : i.val < 1410
  · by_cases h1350 : i.val < 1350
    · let j : Fin 30 := ⟨i.val - 1320, by omega⟩
      have eq : i = (⟨1320 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart44 j
    by_cases h1380 : i.val < 1380
    · let j : Fin 30 := ⟨i.val - 1350, by omega⟩
      have eq : i = (⟨1350 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart45 j
    let j : Fin 30 := ⟨i.val - 1380, by omega⟩
    have eq : i = (⟨1380 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart46 j
  by_cases h1470 : i.val < 1470
  · by_cases h1440 : i.val < 1440
    · let j : Fin 30 := ⟨i.val - 1410, by omega⟩
      have eq : i = (⟨1410 + j.val, by omega⟩ : Fin 1519) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart47 j
    let j : Fin 30 := ⟨i.val - 1440, by omega⟩
    have eq : i = (⟨1440 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart48 j
  by_cases h1500 : i.val < 1500
  · let j : Fin 30 := ⟨i.val - 1470, by omega⟩
    have eq : i = (⟨1470 + j.val, by omega⟩ : Fin 1519) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart49 j
  let j : Fin 19 := ⟨i.val - 1500, by omega⟩
  have eq : i = (⟨1500 + j.val, by omega⟩ : Fin 1519) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact checkedPart50 j

end ParticleLoss.NinetyFourLink
