/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NamedWords.Rounds

@[expose] public section
noncomputable section

namespace ParticleLoss.NamedWords
open Finset Boson Families
open scoped Classical
variable {q : ℕ}

theorem cubic_codewords (X : Occ 3 3) :
    word 3 (cubic three) 0 X = (if pure X.toMultiset 3 then scale 3 else 0) ∧
    word 3 (cubic three) 1 X = (if X.toMultiset = univ.val then 1 else 0) := by
  exact cubic_codewords_proof X

theorem cubic_decoder : Attains 3 (cubic three) := by
  exact cubic_decoder_proof

theorem round_pairs (hq : 2 ≤ q) (he : Even q) (f : Fin q ≃ Option (ZMod (q-1)))
    (g : Fin (q-1) ≃ ZMod (q-1)) (r : ZMod (q-1)) (B : Finset (Fin q)) :
    games f g (g.symm (r+r)) B ↔ pairAt f r B := by
  exact round_pairs_proof hq he f g r B

theorem quartic_codewords (hq : 2 ≤ q) (he : Even q) (f : Fin q ≃ Option (ZMod (q-1)))
    (g : Fin (q-1) ≃ ZMod (q-1)) (r : ZMod (q-1)) (X : Occ q 4) :
    word 4 (quartic (games f g)) 0 X = (if pure X.toMultiset 4 then scale q else 0) ∧
    word 4 (quartic (games f g)) (g.symm (r+r)).succ X =
      (if atRound f r X.toMultiset then (Real.sqrt 2 : ℂ) * scale q else 0) := by
  exact quartic_codewords_proof hq he f g r X

theorem round_code (hq : 2 ≤ q) (he : Even q) :
    ∃ f : Fin q ≃ Option (ZMod (q-1)), ∃ g : Fin (q-1) ≃ ZMod (q-1),
      Function.Bijective (fun r : ZMod (q-1) => g.symm (r+r)) ∧
      Uniform (games f g) 2 2 ∧ Full (games f g) ∧ (q-1)+1 = q ∧
      Equality.Nonnegative (word 4 (quartic (games f g))) ∧
      Corrects (splitLoss q 4 1) (word 4 (quartic (games f g))) := by
  exact round_code_proof hq he

end ParticleLoss.NamedWords
