/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NinetyFourLink.Incidence
import Mathlib.Tactic

/-! # Recovering the earlier forty-six-point table in full -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NinetyFourLink
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart0 : ∀ j : Fin 40, ∀ x, small (⟨0 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨0 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart1 : ∀ j : Fin 40, ∀ x, small (⟨40 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨40 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart2 : ∀ j : Fin 40, ∀ x, small (⟨80 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨80 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart3 : ∀ j : Fin 40, ∀ x, small (⟨120 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨120 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart4 : ∀ j : Fin 40, ∀ x, small (⟨160 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨160 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart5 : ∀ j : Fin 40, ∀ x, small (⟨200 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨200 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart6 : ∀ j : Fin 40, ∀ x, small (⟨240 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨240 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart7 : ∀ j : Fin 40, ∀ x, small (⟨280 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨280 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart8 : ∀ j : Fin 40, ∀ x, small (⟨320 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨320 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem sameWordsPart9 : ∀ j : Fin 15, ∀ x, small (⟨360 + j.val, by omega⟩ : Fin 375) x = FortySixLinks.SevenGroups.color (⟨360 + j.val, by omega⟩ : Fin 375) x := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The inner table retains all four bytes of every earlier cell. -/
theorem sameWords : ∀ i : Fin 375, ∀ x, small i x = FortySixLinks.SevenGroups.color i x := by
  intro i
  by_cases h200 : i.val < 200
  · by_cases h80 : i.val < 80
    · by_cases h40 : i.val < 40
      · let j : Fin 40 := ⟨i.val - 0, by omega⟩
        have eq : i = (⟨0 + j.val, by omega⟩ : Fin 375) := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [eq]
        exact sameWordsPart0 j
      let j : Fin 40 := ⟨i.val - 40, by omega⟩
      have eq : i = (⟨40 + j.val, by omega⟩ : Fin 375) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact sameWordsPart1 j
    by_cases h120 : i.val < 120
    · let j : Fin 40 := ⟨i.val - 80, by omega⟩
      have eq : i = (⟨80 + j.val, by omega⟩ : Fin 375) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact sameWordsPart2 j
    by_cases h160 : i.val < 160
    · let j : Fin 40 := ⟨i.val - 120, by omega⟩
      have eq : i = (⟨120 + j.val, by omega⟩ : Fin 375) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact sameWordsPart3 j
    let j : Fin 40 := ⟨i.val - 160, by omega⟩
    have eq : i = (⟨160 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact sameWordsPart4 j
  by_cases h280 : i.val < 280
  · by_cases h240 : i.val < 240
    · let j : Fin 40 := ⟨i.val - 200, by omega⟩
      have eq : i = (⟨200 + j.val, by omega⟩ : Fin 375) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [eq]
      exact sameWordsPart5 j
    let j : Fin 40 := ⟨i.val - 240, by omega⟩
    have eq : i = (⟨240 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact sameWordsPart6 j
  by_cases h320 : i.val < 320
  · let j : Fin 40 := ⟨i.val - 280, by omega⟩
    have eq : i = (⟨280 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact sameWordsPart7 j
  by_cases h360 : i.val < 360
  · let j : Fin 40 := ⟨i.val - 320, by omega⟩
    have eq : i = (⟨320 + j.val, by omega⟩ : Fin 375) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact sameWordsPart8 j
  let j : Fin 15 := ⟨i.val - 360, by omega⟩
  have eq : i = (⟨360 + j.val, by omega⟩ : Fin 375) := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [eq]
  exact sameWordsPart9 j

/-- The first 375 rows retain the whole cells of the 46-point resolution. -/
theorem nested : Augmented (Ten.classes small) ∧ Augmented (Ten.classes color) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  have eq : small = FortySixLinks.SevenGroups.color := funext fun i => funext (sameWords i)
  have hc : ∀ i x, CellWord.check small i x = true := by
    rw [eq]
    exact FortySixLinks.SevenGroups.checked
  have inner : Augmented (Ten.classes small) := by
    rw [eq]
    exact FortySixLinks.group_embeddings.1
  exact ⟨inner,RowWitness.certify color (by decide)
      (OrderedRows.tested color pairRow tripleRow checked pairChecks tripleChecks),
    MatchedFifty.prefix_cells (by decide) (by decide) small color hc checked
      (fun _ _ => rfl)⟩

/-- The concrete resolutions exhibit the extension. -/
theorem extension : Extension 46 94 := by
  exact ⟨_,_,_,_,nested.1,nested.2.1,nested.2.2⟩

end ParticleLoss.NinetyFourLink
