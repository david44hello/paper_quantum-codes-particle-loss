/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MatchedFifty.Model
public import ParticleLoss.OrderedRows.Statements
public import ParticleLoss.FortySixLinks.Statements
import Mathlib.Tactic

/-! # Full words preserve the entire cell -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MatchedFifty
open Finset ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.RowWitness
open ParticleLoss.FourDesigns ParticleLoss.TriplingSeries

/-- Two checked word tables which agree on the indicated initial rows and
points give an embedding, with no separate scan of the outer cells. -/
theorem prefix_cells {s t q m : ℕ} (hs : s ≤ q) (ht : t ≤ m)
    (a : Colors s t) (b : Colors q m)
    (ha : ∀ i x, CellWord.check a i x = true)
    (hb : ∀ i x, CellWord.check b i x = true)
    (agree : ∀ i x, a i x = b (Fin.castLE ht i) (Fin.castLE hs x)) :
    Within (Ten.classes a) (Ten.classes b) := by
  refine ⟨Fin.castLEEmb hs, Fin.castLEEmb ht, ?_⟩
  rintro i _ ⟨x,rfl⟩
  refine ⟨Fin.castLE hs x, ?_⟩
  change (Ten.cell a i x).map (Fin.castLEEmb hs) =
    Ten.cell b (Fin.castLE ht i) (Fin.castLE hs x)
  ext y
  rw [Finset.mem_map, Ten.mem, ← agree]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (agree i z).symm.trans ((Ten.mem a i x z).mp hz)
  intro hy
  have old := ha i x
  have big := hb (Fin.castLE ht i) y
  simp only [CellWord.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at old big
  rw [hy] at big
  obtain ⟨_,_,_,h0,h1,h2,h3⟩ := old
  have take (n : ℕ) (ok : CellWord.agrees (a i) (a i x) n = true)
      (eq : y.val = n) : ∃ z ∈ Ten.cell a i x, Fin.castLEEmb hs z = y := by
    by_cases hn : n < s
    · simp [CellWord.agrees,hn] at ok
      exact ⟨⟨n,hn⟩,(Ten.mem a i x _).mpr ok,Fin.ext eq.symm⟩
    · simp [CellWord.agrees,hn] at ok
  rcases big.2.2.1 with h|h|h|h
  · exact take _ h0 h
  · exact take _ h1 h
  · exact take _ h2 h
  · exact take _ h3 h

end ParticleLoss.MatchedFifty
