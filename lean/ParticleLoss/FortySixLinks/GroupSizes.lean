/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySixLinks.Model
public import ParticleLoss.CellWord.Statements
public import ParticleLoss.TwoCorners.Statements
import Mathlib.Tactic

/-! # Checking the recorded cells of the first forty-six-point resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySixLinks
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

namespace SevenGroups

set_option maxHeartbeats 16000000 in
private theorem checkedPart0 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨0 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart1 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨40 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart2 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨80 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart3 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨120 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart4 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨160 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart5 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨200 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart6 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨240 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart7 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨280 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart8 : ∀ j : Fin 40, ∀ x, CellWord.check color (⟨320 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem checkedPart9 : ∀ j : Fin 15, ∀ x, CellWord.check color (⟨360 + j.val, by omega⟩ : Fin 375) x = true := by
  decide +kernel

/-- Each label lists its own full membership, with the required order and shape. -/
theorem checked : ∀ i : Fin 375, ∀ x, CellWord.check color i x = true := by
  intro i
  by_cases h0 : i.val < 40
  · let j : Fin 40 := ⟨i.val - 0, by omega⟩
    have eq : i = (⟨0 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart0 j
  by_cases h1 : i.val < 80
  · let j : Fin 40 := ⟨i.val - 40, by omega⟩
    have eq : i = (⟨40 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart1 j
  by_cases h2 : i.val < 120
  · let j : Fin 40 := ⟨i.val - 80, by omega⟩
    have eq : i = (⟨80 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart2 j
  by_cases h3 : i.val < 160
  · let j : Fin 40 := ⟨i.val - 120, by omega⟩
    have eq : i = (⟨120 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart3 j
  by_cases h4 : i.val < 200
  · let j : Fin 40 := ⟨i.val - 160, by omega⟩
    have eq : i = (⟨160 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart4 j
  by_cases h5 : i.val < 240
  · let j : Fin 40 := ⟨i.val - 200, by omega⟩
    have eq : i = (⟨200 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart5 j
  by_cases h6 : i.val < 280
  · let j : Fin 40 := ⟨i.val - 240, by omega⟩
    have eq : i = (⟨240 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart6 j
  by_cases h7 : i.val < 320
  · let j : Fin 40 := ⟨i.val - 280, by omega⟩
    have eq : i = (⟨280 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart7 j
  by_cases h8 : i.val < 360
  · let j : Fin 40 := ⟨i.val - 320, by omega⟩
    have eq : i = (⟨320 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart8 j
  by_cases h9 : i.val < 375
  · let j : Fin 15 := ⟨i.val - 360, by omega⟩
    have eq : i = (⟨360 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact checkedPart9 j
  omega

end SevenGroups

end ParticleLoss.FortySixLinks
