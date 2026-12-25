/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySixLinks.Groups
import Mathlib.Tactic

/-! # A nested resolution of order fourteen -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySixLinks
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

namespace SevenFlats

set_option maxHeartbeats 12000000 in
/-- Every strictly later second point has a recorded two-point cell. -/
theorem pairChecks : ∀ x, OrderedRows.pairTest color pairRow x = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart0 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨0 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart1 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨2 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart2 : ∀ j : Fin 2, OrderedRows.tripleTest color tripleRow (⟨4 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart3 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨6 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart4 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨9 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart5 : ∀ j : Fin 3, OrderedRows.tripleTest color tripleRow (⟨12 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart6 : ∀ j : Fin 4, OrderedRows.tripleTest color tripleRow (⟨15 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart7 : ∀ j : Fin 5, OrderedRows.tripleTest color tripleRow (⟨19 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart8 : ∀ j : Fin 7, OrderedRows.tripleTest color tripleRow (⟨24 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
private theorem tripleChecksPart9 : ∀ j : Fin 15, OrderedRows.tripleTest color tripleRow (⟨31 + j.val, by omega⟩ : Fin 46) = true := by
  decide +kernel

/-- Check all pairs of successors for each first point. -/
theorem tripleChecks : ∀ i : Fin 46, OrderedRows.tripleTest color tripleRow i = true := by
  intro i
  by_cases h0 : i.val < 2
  · let j : Fin 2 := ⟨i.val - 0, by omega⟩
    have eq : i = (⟨0 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart0 j
  by_cases h1 : i.val < 4
  · let j : Fin 2 := ⟨i.val - 2, by omega⟩
    have eq : i = (⟨2 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart1 j
  by_cases h2 : i.val < 6
  · let j : Fin 2 := ⟨i.val - 4, by omega⟩
    have eq : i = (⟨4 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart2 j
  by_cases h3 : i.val < 9
  · let j : Fin 3 := ⟨i.val - 6, by omega⟩
    have eq : i = (⟨6 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart3 j
  by_cases h4 : i.val < 12
  · let j : Fin 3 := ⟨i.val - 9, by omega⟩
    have eq : i = (⟨9 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart4 j
  by_cases h5 : i.val < 15
  · let j : Fin 3 := ⟨i.val - 12, by omega⟩
    have eq : i = (⟨12 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart5 j
  by_cases h6 : i.val < 19
  · let j : Fin 4 := ⟨i.val - 15, by omega⟩
    have eq : i = (⟨15 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart6 j
  by_cases h7 : i.val < 24
  · let j : Fin 5 := ⟨i.val - 19, by omega⟩
    have eq : i = (⟨19 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart7 j
  by_cases h8 : i.val < 31
  · let j : Fin 7 := ⟨i.val - 24, by omega⟩
    have eq : i = (⟨24 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart8 j
  by_cases h9 : i.val < 46
  · let j : Fin 15 := ⟨i.val - 31, by omega⟩
    have eq : i = (⟨31 + j.val, by omega⟩ : Fin 46) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact tripleChecksPart9 j
  omega

end SevenFlats

open SevenFlats in
/-- The second table also passes all three ordered tests. -/
theorem flat_tests : Tested SevenFlats.color := by
  exact OrderedRows.tested color pairRow tripleRow checked pairChecks tripleChecks

open SevenFlats in
set_option maxHeartbeats 16000000 in
/-- The second resolution contains the fourteen. -/
theorem flat_embedding : Augmented (Ten.classes SevenFlats.color) ∧
    Augmented (Ten.classes SevenFlats.small) ∧
    Within (Ten.classes SevenFlats.small) (Ten.classes SevenFlats.color) := by
  refine ⟨RowWitness.certify SevenFlats.color (by decide) flat_tests,?_⟩
  let e : Fin 14 ↪ Fin 46 := Fin.castLEEmb (by decide)
  let f : Fin 39 ↪ Fin 375 := Fin.castLEEmb (by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩


end ParticleLoss.FortySixLinks
