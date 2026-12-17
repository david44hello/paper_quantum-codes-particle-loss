/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySixLinks.FlatSizes
public import ParticleLoss.OrderedRows.Statements
import Mathlib.Tactic

/-! # Nested resolutions of orders ten and sixteen -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySixLinks
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

namespace SevenGroups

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

end SevenGroups

open SevenGroups in
/-- The first table has all required cell sizes, ordered pairs and triples. -/
theorem group_tests : Tested SevenGroups.color := by
  exact OrderedRows.tested color pairRow tripleRow checked pairChecks tripleChecks

namespace SevenGroups

set_option maxHeartbeats 12000000 in
/-- The ten-point corner uses nonconsecutive point and row images. -/
theorem marked : Augmented (Ten.classes ten) ∧ Within (Ten.classes ten) (Ten.classes color) := by
  let e : Fin 10 ↪ Fin 46 := ⟨toPoint,by
    intro x y h
    have hy := congrArg Fin.val h
    change (if x.val < 4 then x.val else x.val+12) =
      (if y.val < 4 then y.val else y.val+12) at hy
    apply Fin.ext
    split_ifs at hy <;> omega⟩
  let f : Fin 21 ↪ Fin 375 := ⟨toRow,by
    intro x y h
    have hy := congrArg Fin.val h
    change (if x.val < 4 then x.val else x.val+46) =
      (if y.val < 4 then y.val else y.val+46) at hy
    apply Fin.ext
    split_ifs at hy <;> omega⟩
  have cells : ∀ i x, (Ten.cell ten i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

set_option maxHeartbeats 18000000 in
/-- The sixteen-point corner uses two initial segments. -/
theorem prefix_sixteen : Augmented (Ten.classes small) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let e : Fin 16 ↪ Fin 46 := Fin.castLEEmb (by decide)
  let f : Fin 50 ↪ Fin 375 := Fin.castLEEmb (by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

end SevenGroups

/-- The same first resolution contains the ten and the sixteen. -/
theorem group_embeddings : Augmented (Ten.classes SevenGroups.color) ∧
    Augmented (Ten.classes SevenGroups.ten) ∧ Augmented (Ten.classes SevenGroups.small) ∧
    Within (Ten.classes SevenGroups.ten) (Ten.classes SevenGroups.color) ∧
    Within (Ten.classes SevenGroups.small) (Ten.classes SevenGroups.color) := by
  exact ⟨RowWitness.certify SevenGroups.color (by decide) group_tests,
    SevenGroups.marked.1,SevenGroups.prefix_sixteen.1,
    SevenGroups.marked.2,SevenGroups.prefix_sixteen.2⟩


end ParticleLoss.FortySixLinks
