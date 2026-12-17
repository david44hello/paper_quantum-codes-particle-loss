/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Damping.Trials
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Damping
open Finset Nested
open scoped ComplexConjugate
variable {q N t : ℕ} {I A E : Type} {γ : ℝ}

/-- A nonzero local factor forces the occupation before the damping. -/
theorem entry_support {Y T B : Finset (Fin q)} (hne : entry γ T Y B ≠ 0) :
    Disjoint Y T ∧ Y ∪ T = B := by
  have atSite (i : Fin q) := Finset.prod_ne_zero_iff.mp hne i (mem_univ i)
  constructor
  · refine disjoint_left.mpr fun i hy ht => ?_
    have h := atSite i
    simp [site, hy, ht] at h
  · ext i
    have h := atSite i
    by_cases ht : i ∈ T <;> by_cases hy : i ∈ Y <;> by_cases hb : i ∈ B <;>
      simp [site, ht, hy, hb] at h ⊢

theorem product_indicator (X : Finset (Fin q)) (z : ℂ) :
    (∏ i : Fin q, if i ∈ X then z else 1) = z ^ X.card := by
  rw [← Finset.prod_filter]
  simp

/-- No factor for an unexcited site. The two occupied subsets each
supply a fixed square root for every one of their elements. -/
theorem entry_hit (γ : ℝ) {Y T : Finset (Fin q)} (hd : Disjoint Y T) :
    entry γ T Y (Y ∪ T) =
      (Real.sqrt γ : ℂ)^T.card * (Real.sqrt (1-γ) : ℂ)^Y.card := by
  rw [← product_indicator, ← product_indicator, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases ht : i ∈ T
  · have hy := disjoint_left.mp hd.symm ht
    simp [site, hy, ht]
  · by_cases hy : i ∈ Y <;> simp [site, hy, ht]

/-- A mask contributes only on the corresponding weight sector, including
the impossibility of more jumps than excitations. -/
theorem support_proof (γ : ℝ) (v : Sector q N → ℂ) (Y T : Finset (Fin q))
    (hne : damp γ v Y T ≠ 0) :
    Disjoint Y T ∧ Y.card + T.card = N := by
  by_contra h
  apply hne
  apply sum_eq_zero
  intro B _
  suffices entry γ T Y B.val = 0 by rw [this, zero_mul]
  by_contra hn
  obtain ⟨hd,he⟩ := entry_support hn
  exact h ⟨hd, by rw [← card_union_of_disjoint hd, he, B.property]⟩

/-- The surviving and decayed bits give the same factors for every input
occupation at fixed count. -/
theorem amplitude_proof (ht : t ≤ N) (γ : ℝ) (v : Sector q N → ℂ)
    (Y : Sector q (N-t)) (T : Sector q t) :
    damp γ v Y.val T.val =
      (Real.sqrt γ : ℂ)^t * (Real.sqrt (1-γ) : ℂ)^(N-t) *
      (Real.sqrt (N.choose t : ℝ) : ℂ) * splitLoss q N t false v Y T := by
  unfold splitLoss
  by_cases hc : (Y.val ∪ T.val).card = N
  · let B : Sector q N := ⟨Y.val ∪ T.val,hc⟩
    have hd := (SquareFree.join_disjoint (Nat.sub_add_cancel ht) Y T).mp hc
    have hn : 0 < N.choose t := Nat.choose_pos ht
    have hr : (Real.sqrt (N.choose t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [dite_eq_left hc, damp, sum_eq_single B]
    · change entry γ T.val Y.val (Y.val ∪ T.val) * v B = _ * (v B * _ * _)
      rw [entry_hit γ hd, T.property, Y.property]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, mul_one, scale]
      field_simp
    · intro C _ hne
      suffices entry γ T.val Y.val C.val = 0 by rw [this, zero_mul]
      exact by_contradiction fun hn => hne (Subtype.ext (entry_support hn).2.symm)
    · simp
  · rw [dite_eq_right hc, mul_zero]
    by_contra hn
    exact hc ((SquareFree.join_disjoint (Nat.sub_add_cancel ht) Y T).mpr
      (support_proof γ v Y.val T.val hn).1)

end ParticleLoss.Damping
