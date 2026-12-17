/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NamedWords.Pairs
public import ParticleLoss.Affine.MatchingRecovery
import Mathlib.Tactic

/-! # The matching words with the one extra word -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NamedWords
open Finset Boson Families
open scoped Classical
variable {q : ℕ}
theorem quartic_codewords_proof (hq : 2 ≤ q) (he : Even q) (f : Fin q ≃ Option (ZMod (q-1)))
    (g : Fin (q-1) ≃ ZMod (q-1)) (r : ZMod (q-1)) (X : Occ q 4) :
    word 4 (quartic (games f g)) 0 X = (if pure X.toMultiset 4 then scale q else 0) ∧
    word 4 (quartic (games f g)) (g.symm (r+r)).succ X =
      (if atRound f r X.toMultiset then (Real.sqrt 2 : ℂ) * scale q else 0) := by
  have m := (games_resolution f g (twice hq he)).1
  constructor
  · apply pure_word (by decide)
    simp [quartic,pure]
  · have iff : quartic (games f g) (g.symm (r+r)).succ X.toMultiset ↔
        atRound f r X.toMultiset := by
      constructor
      · rintro (⟨hz,_⟩ | ⟨a,ha,B,hb,hx⟩)
        · exact (Fin.succ_ne_zero _ hz).elim
        obtain rfl := Fin.succ_injective _ ha
        exact ⟨B,(round_pairs_proof hq he f g r B).mp hb,by simpa [m.size _ _ hb] using hx⟩
      · rintro ⟨B,hb,hx⟩
        have hit := (round_pairs_proof hq he f g r B).mpr hb
        exact .inr ⟨_,rfl,B,hit,by simpa [m.size _ _ hit] using hx⟩
    by_cases h : atRound f r X.toMultiset
    · rw [word,ite_eq_left (iff.mpr h),ite_eq_left h]
      obtain ⟨B,hb,hx⟩ := h
      have size := m.size _ _ ((round_pairs_proof hq he f g r B).mpr hb)
      rw [hx,Multiset.toFinset_add,val_toFinset,union_idempotent,size,Nat.cast_ofNat]
    · rw [word,ite_eq_right (mt iff.mp h),ite_eq_right h]

theorem round_code_proof (hq : 2 ≤ q) (he : Even q) :
    ∃ f : Fin q ≃ Option (ZMod (q-1)), ∃ g : Fin (q-1) ≃ ZMod (q-1),
      Function.Bijective (fun r : ZMod (q-1) => g.symm (r+r)) ∧
      Uniform (games f g) 2 2 ∧ Full (games f g) ∧ (q-1)+1 = q ∧
      Equality.Nonnegative (word 4 (quartic (games f g))) ∧
      Corrects (splitLoss q 4 1) (word 4 (quartic (games f g))) := by
  have nz : NeZero (q-1) := ⟨by omega⟩
  let f : Fin q ≃ Option (ZMod (q-1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, ZMod.card, Fintype.card_fin]; omega)
  let g : Fin (q-1) ≃ ZMod (q-1) :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])
  obtain ⟨m,full⟩ := games_resolution f g (twice hq he)
  obtain ⟨lab,hs⟩ := Affine.matching_split m full
  refine ⟨f,g,g.symm.bijective.comp (twice hq he),m,full,by omega,?_,
    Affine.embedded_corrects (e := lab) (by omega) 0 hs⟩
  intro k B
  unfold word
  split
  · unfold scale
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨_,by positivity,rfl⟩
  · exact ⟨0,le_rfl,by simp⟩

end ParticleLoss.NamedWords
