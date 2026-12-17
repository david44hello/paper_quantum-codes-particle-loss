/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoCorners.Model
public import ParticleLoss.Decade.Statements
import Mathlib.Tactic

/-! # One table with the specified embeddings -/
@[expose] public section
noncomputable section

namespace ParticleLoss.TwoCorners
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

set_option maxHeartbeats 40000000 in
/-- The explicit rows have the two allowed cell sizes. -/
theorem sizes : ∀ i x, (Ten.cell color i x).card = 4 ∨ (Ten.cell color i x).card = 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
/-- Every increasing pair occurs in its specified row as a two-point cell. -/
theorem pairs : ∀ x y, x < y → PairAt color x y (pairRow x y) := by
  unfold PairAt
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- Every increasing triple occurs in its specified row. -/
theorem triples : ∀ x y z, x < y → y < z → TripleAt color x y z (tripleRow x y z) := by
  unfold TripleAt
  decide +kernel

/-- The full indexed thirty-four point table is an augmented resolution. -/
theorem resolution : Augmented (Ten.classes color) := by
  exact RowWitness.certify color (by decide) ⟨sizes,
    fun x y h => ⟨_,pairs x y h⟩,fun x y z h g => ⟨_,triples x y z h g⟩⟩

set_option maxHeartbeats 8000000 in
/-- The first eight points give a subsystem of the selected sixteen. -/
theorem first_eight : Augmented (Ten.classes eight) ∧
    Within (Ten.classes eight) (Ten.classes small) := by
  let e : Fin 8 ↪ Fin 16 := Fin.castLEEmb (by decide)
  let f : Fin 14 ↪ Fin 50 := Fin.castLEEmb (by decide)
  have cells : ∀ i x, (Ten.cell eight i x).map e = Ten.cell small (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

set_option maxHeartbeats 12000000 in
/-- The first fifty rows realize the sixteen-point subsystem. -/
theorem first_sixteen : Augmented (Ten.classes small) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let e : Fin 16 ↪ Fin 34 := Fin.castLEEmb (by decide)
  let f : Fin 50 ↪ Fin 209 := Fin.castLEEmb (by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

set_option maxHeartbeats 8000000 in
/-- The specified ten-point subsystem occurs in the same outer table. -/
theorem second_ten : Augmented (Ten.classes ten) ∧
    Within (Ten.classes ten) (Ten.classes color) := by
  let e : Fin 10 ↪ Fin 34 := ⟨toPoint,by
    intro x y h
    have hy := congrArg Fin.val h
    change (if x.val < 4 then x.val else x.val+12) =
      (if y.val < 4 then y.val else y.val+12) at hy
    apply Fin.ext
    split_ifs at hy <;> omega⟩
  let f : Fin 21 ↪ Fin 209 := ⟨toRow,by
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

/-- All three embeddings, including the binary one. -/
theorem extensions : Extension 8 16 ∧ Extension 16 34 ∧ Extension 10 34 := by
  exact ⟨⟨_,_,_,_,first_eight.1,first_sixteen.1,first_eight.2⟩,
    ⟨_,_,_,_,first_sixteen.1,resolution,first_sixteen.2⟩,
    ⟨_,_,_,_,second_ten.1,resolution,second_ten.2⟩⟩

/-- It suffices to supply the ten remaining extensions, one witness at a time. -/
theorem sufficient (h : ThirteenInputs.Holds remaining) : AugmentedInput ∧ QuadrupleInput := by
  apply Decade.sufficient extensions.1
  intro p hp
  have sub : ∀ a ∈ Decade.twelve, a = (10,34) ∨ a = (16,34) ∨ a ∈ remaining := by
    decide +kernel
  rcases sub p hp with rfl|rfl|hm
  · exact extensions.2.2
  · exact extensions.2.1
  · exact h p hm

end ParticleLoss.TwoCorners
