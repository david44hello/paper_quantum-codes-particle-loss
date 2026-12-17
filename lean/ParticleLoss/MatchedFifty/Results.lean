/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MatchedFifty.Incidence
import Mathlib.Tactic

/-! # Fifty-point consequences and remaining links -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MatchedFifty
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

/-- Reuse the listed rows at the inner order. The checks below verify every index anew. -/
def innerPair (x y : Fin 16) : Fin 50 :=
  ⟨(pairRow (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)).val % 50,
    Nat.mod_lt _ (by decide)⟩

def innerTriple (x y z : Fin 16) : Fin 50 :=
  ⟨(tripleRow (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)
    (Fin.castLE (by decide) z)).val % 50, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 20000000 in
theorem innerCells : ∀ i x, CellWord.check small i x = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem innerPairs : ∀ x, OrderedRows.pairTest small innerPair x = true := by
  decide +kernel

set_option maxHeartbeats 22000000 in
theorem innerTriples : ∀ x, OrderedRows.tripleTest small innerTriple x = true := by
  decide +kernel

/-- The initial rows support the entire smaller system. -/
theorem innerResolution : Augmented (Ten.classes small) := by
  exact RowWitness.certify small (by decide)
    (OrderedRows.tested small innerPair innerTriple innerCells innerPairs innerTriples)

set_option maxHeartbeats 18000000 in
/-- The fourteen meets the sixteen in its first four points. -/
theorem marked : Augmented (Ten.classes fourteen) ∧
    Within (Ten.classes fourteen) (Ten.classes color) := by
  let e : Fin 14 ↪ Fin 50 := ⟨toPoint,by
    intro x y h
    have hy := congrArg Fin.val h
    change (if x.val < 4 then x.val else x.val+12) =
      (if y.val < 4 then y.val else y.val+12) at hy
    apply Fin.ext
    split_ifs at hy <;> omega⟩
  let f : Fin 39 ↪ Fin 441 := ⟨toRow,by
    intro x y h
    have hy := congrArg Fin.val h
    change (if x.val < 4 then x.val else x.val+46) =
      (if y.val < 4 then y.val else y.val+46) at hy
    apply Fin.ext
    split_ifs at hy <;> omega⟩
  have cells : ∀ i x, (Ten.cell fourteen i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply SortedDesign.sorted
    unfold SortedDesign.Good
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

/-- Both smaller tables are embedded in the same verified resolution. -/
theorem nested : Augmented (Ten.classes color) ∧ Augmented (Ten.classes small) ∧
    Augmented (Ten.classes fourteen) ∧ Within (Ten.classes small) (Ten.classes color) ∧
    Within (Ten.classes fourteen) (Ten.classes color) := by
  exact ⟨RowWitness.certify color (by decide)
      (OrderedRows.tested color pairRow tripleRow checked pairChecks tripleChecks),
    innerResolution,marked.1,
    prefix_cells (by decide) (by decide) small color innerCells checked (fun _ _ => rfl),
    marked.2⟩

/-- The sixteen-point subsystem starts the chain through 118. -/
theorem extensions : Extension 14 50 ∧ Extension 16 50 ∧ Extension 50 118 := by
  obtain ⟨h,hs,hf,isub,ifour⟩ := nested
  have e : Extension 16 50 := ⟨_,_,_,_,hs,h,isub⟩
  exact ⟨⟨_,_,_,_,hf,h,ifour⟩,e,StemChain.next_order (by decide) (by decide) 1 rfl e⟩

/-- Unrestricted witnesses and decoders for the chain and all doublings.
Ordinary and square-free conclusions start at positive doublings. -/
theorem families (j : ℕ) : Family (34*2^j-18) := by
  exact StemChain.families (s := 16) (by decide) (by decide) 1 extensions.2.1 j

/-- Every admissible order below 146 has the unrestricted conclusions. -/
theorem bounded {v : ℕ} (hv : 2 ≤ v) (hu : v < 146) (he : Even v) (hd : ¬ 3 ∣ v) :
    Family v := by
  by_cases h : v < 118
  · exact FortySixLinks.bounded hv h he hd
  by_cases hr : v % 12 = 2 ∨ v % 12 = 10
  · have cases : v = 118 ∨ v = 122 ∨ v = 130 ∨ v = 134 ∨ v = 142 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact MatchedFifty.families 2
    · exact (StemChain.chains 4).1
    · exact TenInTwentyTwo.examples.1
    · exact FortySix.chain 2
    · have e := Replacement.transitive (by decide) SevenOrders.base4 extensions.1
      exact StemChain.families (s := 4) (by decide) (by decide) 3 e 2
  obtain ⟨w,rfl⟩ := he
  have hw : 2 ≤ w := by omega
  have even : Even w := even_iff_two_dvd.mpr (by omega)
  have a := FirstRange.initial (FortySixLinks.bounded hw (by omega) even (by omega))
  exact with_decoder hv (FourDesigns.iterate hv ⟨w,rfl⟩
    (add_pairs hv ⟨w,rfl⟩ (FourDesigns.double hw even a)))

/-- Ordinary and square-free conclusions in the two residues below 292. -/
theorem ordinary {v : ℕ} (hu : v < 292) (hr : v % 12 = 4 ∨ v % 12 = 8) :
    Ordinary v ∧ AllCodes v := by
  have h := bounded (v := v/2) (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) (by omega)
  have both := (h.1 0).2.2
  rw [show v/2*2^(0+1) = v by norm_num; omega] at both
  exact both

/-- These five independent embeddings suffice for both full design inputs. -/
theorem sufficient (h : ThirteenInputs.Holds five) : AugmentedInput ∧ QuadrupleInput := by
  apply FortySixLinks.sufficient
  intro p hp
  have sub : ∀ a ∈ FortySixLinks.seven, a = (14,50) ∨ a = (16,50) ∨ a ∈ five := by
    decide +kernel
  rcases sub p hp with rfl|rfl|hm
  · exact extensions.1
  · exact extensions.2.1
  · exact h p hm

end ParticleLoss.MatchedFifty
