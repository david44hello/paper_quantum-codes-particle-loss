/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Labelling
import Mathlib.Tactic

/-! # Trace-preserving recovery by a survivor permutation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {P : Supports q K} {W : Fin K → Occ q N → ℂ}
variable {e : Fin K × Occ q 1 ≃ Occ q (N-1)}

theorem permutation_tp (N : ℕ) (e : Fin K × Occ q 1 ≃ Occ q (N-1)) :
    TP (decoder N e) := by
  intro Y Z
  obtain ⟨⟨k,T⟩,rfl⟩ := e.surjective Y
  simp only [decoder, Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and, ite_mul, zero_mul,
    one_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases h : Z = e (k,T)
  · simp [h]
  · simp [h,Ne.symm h]

def Labelled (W : Fin K → Occ q N → ℂ) (e : Fin K × Occ q 1 ≃ Occ q (N-1)) : Prop :=
  ∀ k Y T, splitLoss q N 1 (W k) Y T = if Y = e (k,T) then scale q else 0

theorem decoded (h : Labelled W e) (S : Occ q 1) (k l : Fin K) (T : Occ q 1) :
    decode (decoder N e) (splitLoss q N 1 (W l)) S k T =
      if k = l ∧ S = T then scale q else 0 := by
  unfold Labelled at h
  simp only [decode,decoder,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,↓reduceIte,
    h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem recover (hq : 1 ≤ q) (h : Labelled W e) :
    Recovers (splitLoss q N 1) W (decoder N e) := by
  refine ⟨permutation_tp N e, ?_⟩
  intro k l x y
  by_cases hx : x = k
  · subst x
    by_cases hy : y = l
    · subst y
      simp only [decoded h, true_and, ↓reduceIte]
      simp [ite_mul, sector_card, Nested.normalized q hq]
    · simp [decoded h,hy]
  · simp [decoded h,hx]

/-- A split preserves cross terms as well as norms. -/
theorem split_pair (hN : 1 ≤ N) (W : Fin K → Occ q N → ℂ) (k l : Fin K) :
    (∑ Y, ∑ T, splitLoss q N 1 (W k) Y T * conj (splitLoss q N 1 (W l) Y T)) =
      ∑ B, W k B * conj (W l B) := by
  let X := Matrix.of (fun B j => W j B)
  have h := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ => M l k)
    (Bound.matrix_tp (cut_tp (q := q) (Nat.sub_add_cancel hN)) X)
  simpa only [X, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ← starRingEnd_apply, Matrix.of_apply, splitLoss, mul_comm] using h

theorem orthogonal (hN : 1 ≤ N) (hq : 1 ≤ q) (h : Labelled W e) : Orth W := by
  intro k l
  rw [← split_pair hN, sum_comm]
  unfold Labelled at h
  simp only [h, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, and_true]
  by_cases he : k = l
  · simp [he, sector_card, Nested.normalized q hq]
  · simp [he]

theorem attains (hq : 1 ≤ q) (hN : 1 ≤ N) (h : Layout N P)
    (count : K*q = (q+N-2).choose (N-1)) : Attains N P := by
  obtain ⟨lab,spec⟩ := label_exists hN h count
  have hs : Labelled (word N P) lab := label_split hN h lab spec
  have hr := recover hq hs
  refine ⟨?_,⟨orthogonal hN hq hs, Occ q 1, inferInstance, decoder N lab, hr⟩,
    count, lab, hs, hr⟩
  intro k B
  unfold word
  split
  · unfold scale
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨_,by positivity,rfl⟩
  · exact ⟨0,le_rfl,by simp⟩

end ParticleLoss.Families
