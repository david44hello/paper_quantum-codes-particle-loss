/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CellWord.Model
public import ParticleLoss.Ten.Certificate
import Mathlib.Tactic

/-! # The fiber of a checked word consists exactly of its named points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.CellWord
open Finset ParticleLoss.RowWitness
variable {q m : ℕ}

private theorem population (u : Colors q m) (h : ∀ i x, check u i x = true)
    (i : Fin m) (x : Fin q) :
    ((Ten.cell u i x).card = 4 ∨ (Ten.cell u i x).card = 2) ∧
      (digit (u i x) 0 = digit (u i x) 2 → (Ten.cell u i x).card = 2) := by
  let val : Fin q ↪ ℕ := ⟨Fin.val,fun _ _ e => Fin.ext e⟩
  have hx := h i x
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hx
  obtain ⟨hab,shape,_,ha,hb,hc,hd⟩ := hx
  have back (a : ℕ) (ok : agrees (u i) (u i x) a = true) :
      a ∈ (Ten.cell u i x).map val := by
    by_cases bound : a < q
    · simp [agrees,bound] at ok
      exact mem_map.mpr ⟨⟨a,bound⟩,(Ten.mem _ _ _ _).mpr ok,rfl⟩
    · simp [agrees,bound] at ok
  have eq : (Ten.cell u i x).map val =
      {digit (u i x) 0, digit (u i x) 1, digit (u i x) 2, digit (u i x) 3} := by
    ext a
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hy
      obtain ⟨y,hcell,rfl⟩ := mem_map.mp hy
      have ok := h i y
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
      rw [(Ten.mem u i x y).mp hcell] at ok
      exact ok.2.2.1
    · rintro (rfl|rfl|rfl|rfl)
      · exact back _ ha
      · exact back _ hb
      · exact back _ hc
      · exact back _ hd
  have size := congrArg Finset.card eq
  rw [card_map] at size
  rw [size]
  rcases shape with ⟨hac,hbd⟩|⟨hbc,hcd⟩
  · rw [← hac,← hbd,insert_eq_of_mem (by simp : digit (u i x) 0 ∈
      ({digit (u i x) 1,digit (u i x) 0,digit (u i x) 1} : Finset ℕ)),
      insert_eq_of_mem (by simp : digit (u i x) 1 ∈
        ({digit (u i x) 0,digit (u i x) 1} : Finset ℕ))]
    simp [hab.ne]
  · simp [hab.ne,hbc.ne,hcd.ne,(hab.trans hbc).ne,(hbc.trans hcd).ne,
      ((hab.trans hbc).trans hcd).ne]

theorem sizes_proof (u : Colors q m) (h : ∀ i x, check u i x = true) :
    ∀ i x, (Ten.cell u i x).card = 4 ∨ (Ten.cell u i x).card = 2 :=
  fun i x => (population u h i x).1

theorem pair_proof (u : Colors q m) (h : ∀ i x, check u i x = true)
    (x y : Fin q) (i : Fin m) (hp : pairCheck u x y i = true) :
    PairAt u x y i := by
  simp only [pairCheck, Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1,(population u h i x).2 hp.2⟩

end ParticleLoss.CellWord
