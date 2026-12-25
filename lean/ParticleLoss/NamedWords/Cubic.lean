/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NamedWords.Model
public import ParticleLoss.Families.Cubic
import Mathlib.Tactic

/-! # Coefficient formulas for the three-mode example -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NamedWords
open Finset Boson Families
open scoped Classical
variable {q : ℕ}
theorem pure_word {N K : ℕ} (hN : 0 < N) (P : Supports q K) (k : Fin K) (X : Occ q N)
    (h : P k X.toMultiset ↔ pure X.toMultiset N) :
    word N P k X = if pure X.toMultiset N then scale q else 0 := by
  by_cases hp : pure X.toMultiset N
  · rw [word,ite_eq_left (h.mpr hp),ite_eq_left hp]
    obtain ⟨i,he⟩ := hp
    rw [he,Multiset.toFinset_replicate]
    simp [hN.ne']
  · rw [word,ite_eq_right (mt h.mp hp),ite_eq_right hp]

theorem vacant (B : Finset (Fin 3)) : ¬ three 0 B := by
  rintro ⟨a,ha,_⟩
  exact Fin.succ_ne_zero a ha

theorem single_row (B : Finset (Fin 3)) : three 1 B ↔ B = univ := by
  constructor
  · rintro ⟨_,_,he⟩
    exact he
  · exact fun he => ⟨0,rfl,he⟩

theorem cubic_codewords_proof (X : Occ 3 3) :
    word 3 (cubic three) 0 X = (if pure X.toMultiset 3 then scale 3 else 0) ∧
    word 3 (cubic three) 1 X = (if X.toMultiset = univ.val then 1 else 0) := by
  constructor
  · apply pure_word (by decide)
    simp [cubic,Through,vacant,pure]
  · have ht (i : Fin 3) : Through three 3 i 1 :=
      ⟨univ,(single_row _).mpr rfl,by simp,mem_univ _⟩
    have hf : cubic three 1 X.toMultiset ↔ X.toMultiset = univ.val := by
      simp [cubic,ht,single_row]
    by_cases he : X.toMultiset = univ.val
    · rw [word,ite_eq_left (hf.mpr he),ite_eq_left he,he,val_toFinset,card_univ,Fintype.card_fin,scale]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
    · rw [word,ite_eq_right (mt hf.mp he),ite_eq_right he]

theorem cubic_decoder_proof : Attains 3 (cubic three) := by
  let D : Blocks 3 1 := fun _ B => B = univ
  have d : Uniform D 3 2 := by
    refine ⟨?_,?_,?_⟩
    · intro k B eq
      rw [show B = univ from eq]
      simp
    · intro k B C hb hc _ _ _
      exact Eq.trans hb (Eq.symm hc)
    · intro A _
      refine ⟨(0,univ),⟨rfl,by simp,subset_univ A⟩,?_⟩
      rintro ⟨k,B⟩ ⟨hb,_,_⟩
      exact Prod.ext (Subsingleton.elim _ _) hb
  have full : Full D := fun _ i => ⟨univ,rfl,mem_univ i⟩
  obtain ⟨eh,_,ec⟩ := empty_class (by decide) d full
  exact (cubic_code (by decide) eh ec).1

end ParticleLoss.NamedWords
