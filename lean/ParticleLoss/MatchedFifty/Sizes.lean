/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MatchedFifty.Prefix
import Mathlib.Tactic

/-! # The fifty-point membership checks -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MatchedFifty
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 20000000 in
private theorem checkedPart0 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨0 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart1 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨40 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart2 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨80 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart3 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨120 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart4 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨160 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart5 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨200 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart6 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨240 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart7 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨280 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart8 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨320 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart9 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨360 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkedPart10 : ∀ j : Fin 41, ∀ x, CellWord.check color (⟨400 + j.val, by omega⟩ : Fin 441) x = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The recorded members agree with every full word. -/
theorem checked : ∀ i : Fin 441, ∀ x, CellWord.check color i x = true := by
  intro i
  by_cases h200 : i.val < 200
  · by_cases h80 : i.val < 80
    · by_cases h40 : i.val < 40
      · let j : Fin 40 := ⟨i.val - 0, by omega⟩
        have eq : i = (⟨0 + j.val, by omega⟩ : Fin 441) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact checkedPart0 j
      let j : Fin 40 := ⟨i.val - 40, by omega⟩
      have eq : i = (⟨40 + j.val, by omega⟩ : Fin 441) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart1 j
    by_cases h120 : i.val < 120
    · let j : Fin 40 := ⟨i.val - 80, by omega⟩
      have eq : i = (⟨80 + j.val, by omega⟩ : Fin 441) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart2 j
    by_cases h160 : i.val < 160
    · let j : Fin 40 := ⟨i.val - 120, by omega⟩
      have eq : i = (⟨120 + j.val, by omega⟩ : Fin 441) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart3 j
    let j : Fin 40 := ⟨i.val - 160, by omega⟩
    have eq : i = (⟨160 + j.val, by omega⟩ : Fin 441) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart4 j
  by_cases h320 : i.val < 320
  · by_cases h240 : i.val < 240
    · let j : Fin 40 := ⟨i.val - 200, by omega⟩
      have eq : i = (⟨200 + j.val, by omega⟩ : Fin 441) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart5 j
    by_cases h280 : i.val < 280
    · let j : Fin 40 := ⟨i.val - 240, by omega⟩
      have eq : i = (⟨240 + j.val, by omega⟩ : Fin 441) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact checkedPart6 j
    let j : Fin 40 := ⟨i.val - 280, by omega⟩
    have eq : i = (⟨280 + j.val, by omega⟩ : Fin 441) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart7 j
  by_cases h360 : i.val < 360
  · let j : Fin 40 := ⟨i.val - 320, by omega⟩
    have eq : i = (⟨320 + j.val, by omega⟩ : Fin 441) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart8 j
  by_cases h400 : i.val < 400
  · let j : Fin 40 := ⟨i.val - 360, by omega⟩
    have eq : i = (⟨360 + j.val, by omega⟩ : Fin 441) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart9 j
  let j : Fin 41 := ⟨i.val - 400, by omega⟩
  have eq : i = (⟨400 + j.val, by omega⟩ : Fin 441) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact checkedPart10 j

/-- The explicit rows have the two allowed cell sizes. -/
theorem sizes : ∀ i x, (Ten.cell color i x).card = 4 ∨ (Ten.cell color i x).card = 2 := by
  exact CellWord.sizes color checked

end ParticleLoss.MatchedFifty
