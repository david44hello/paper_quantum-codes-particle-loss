/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.MatchingRows
public import ParticleLoss.Padding.Recovery
import Mathlib.Tactic

/-! # Recovery for the matching words including unused survivor coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

open Boson

def readPair (q K : ℕ) : Recovery K (Fin K × Occ q 1) (Occ q 1) :=
  fun T k p => if p = (k,T) then 1 else 0

theorem readPair_tp (q K : ℕ) : TP (readPair q K) := by
  rintro ⟨k,T⟩ ⟨l,S⟩
  simp only [readPair, Prod.mk.injEq, ite_and, ite_mul, zero_mul,
    one_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases e : l = k
  · subst l
    by_cases t : S = T
    · subst S
      simp
    · simp [t, Ne.symm t]
  · simp [e, Ne.symm e]

variable {W : Fin K → Occ q 4 → ℂ} {e : Fin K × Occ q 1 ↪ Occ q 3}

def Embedded (W : Fin K → Occ q 4 → ℂ) (e : Fin K × Occ q 1 ↪ Occ q 3) : Prop :=
  ∀ k Y T, Boson.splitLoss q 4 1 (W k) Y T = if Y = e (k,T) then scale q else 0

def readOn (e : Fin K × Occ q 1 ↪ Occ q 3) (j : Fin K) :=
  Padding.extendRecovery e j (readPair q K)

theorem read_used (h : Embedded W e) (j : Fin K) (S T : Occ q 1) (k x : Fin K) :
    decode (readOn e j) (Boson.splitLoss q 4 1 (W k)) (.inl S) x T =
      if x = k ∧ S = T then scale q else 0 := by
  unfold Embedded at h
  simp only [decode, h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp [readOn, Padding.extendRecovery, readPair, eq_comm, ite_mul]

theorem read_unused (h : Embedded W e) (j : Fin K) (Y : Occ q 3) (T : Occ q 1) (k x : Fin K) :
    decode (readOn e j) (Boson.splitLoss q 4 1 (W k)) (.inr Y) x T = 0 := by
  unfold Embedded at h
  simp only [decode, h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp [readOn, Padding.extendRecovery]

theorem embedded_corrects (hq : 1 ≤ q) (j : Fin K) (h : Embedded W e) :
    Corrects (Boson.splitLoss q 4 1) W := by
  refine ⟨?_, Occ q 1 ⊕ Occ q 3, inferInstance, readOn e j,
    Padding.extend_tp e j (readPair_tp q K),?_⟩
  · intro k l
    rw [← Families.split_pair (by decide : 1 ≤ 4), Finset.sum_comm]
    unfold Embedded at h
    simp only [h, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, e.injective.eq_iff,
      Prod.mk.injEq, and_true]
    by_cases same : k = l
    · simp [same, Boson.sector_card, Nested.normalized q hq]
    · simp [same]
  intro k l x y
  rw [Fintype.sum_sum_type]
  simp only [read_unused h, zero_mul, sum_const_zero, add_zero, read_used h]
  by_cases hx : x = k
  · subst x
    by_cases hy : y = l
    · subst y
      simp only [true_and, ↓reduceIte]
      simp [ite_mul, Boson.sector_card, Nested.normalized q hq]
    · simp [hy]
  · simp [hx]

theorem matching_words (hq : 2 ≤ q) (even : Even q) :
    ∃ M : Blocks q (q-1), Uniform M 2 2 ∧ Full M ∧ (q-1)+1 = q ∧
      Equality.Nonnegative (Families.word 4 (quartic M)) ∧
      Corrects (Boson.splitLoss q 4 1) (Families.word 4 (quartic M)) := by
  obtain ⟨M,m,f⟩ := matching_resolution hq even
  obtain ⟨lab,hs⟩ := matching_split m f
  refine ⟨M,m,f,by omega,?_,embedded_corrects (e := lab) (by omega) 0 hs⟩
  intro k B
  unfold Families.word
  split
  · unfold scale
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨_,by positivity,rfl⟩
  · exact ⟨0,le_rfl,by simp⟩

end ParticleLoss.Affine
