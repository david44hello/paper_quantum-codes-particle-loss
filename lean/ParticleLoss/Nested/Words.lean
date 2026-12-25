/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Incidence
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

@[simp] theorem conj_scale (n : ℕ) : conj (scale n) = scale n := by simp [scale]

theorem scale_mul (m n : ℕ) : scale m * scale n = scale (m*n) := by
  simp only [scale, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul,
    mul_inv]

theorem scale_sq (n : ℕ) : scale n * scale n = (n : ℂ)⁻¹ := by
  unfold scale
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp

theorem normalized (n : ℕ) (hn : 0 < n) : (n : ℂ) * (scale n * scale n) = 1 := by
  rw [scale_sq, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

theorem sign_unit (fermion : Bool) (Y : Sector q (N-t)) (T : Sector q t) :
    sign (N := N) fermion Y T * conj (sign (N := N) fermion Y T) = 1 := by
  cases fermion
  · simp [sign]
  · simp [sign, ← mul_pow]

theorem eta_unit (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω)
    (fermion : Bool) (k : Fin K) (T : Sector q t) :
    eta D ω fermion k T * conj (eta D ω fermion k T) = 1 := by
  unfold eta
  rw [map_mul, mul_mul_mul_comm, hω _ (parent_mem D k T), sign_unit, one_mul]

theorem class_pos (D : Design q N t K) (k : Fin K) : 0 < (classBlocks D k).card := by
  have h := (dimension_proof D).2.1
  rw [← class_count_proof D k] at h
  exact Nat.pos_of_mul_pos_right h

theorem orthogonal_proof (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω) :
    Orth (word D ω) := by
  intro k l
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl]
    have hs (B : Sector q N) : word D ω k B * conj (word D ω k B) =
        if D.color B = some k then scale (classBlocks D k).card *
          scale (classBlocks D k).card else 0 := by
      by_cases hc : D.color B = some k
      · have hu := hω B (by simp [blocks, hc])
        simp only [word, ite_eq_left hc, map_mul, conj_scale]
        rw [mul_mul_mul_comm, hu, one_mul]
      · simp [word,hc]
    simp_rw [hs]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact normalized _ (class_pos D k)
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro B _
    by_cases hc : D.color B = some k
    · simp [word, hc, h]
    · simp [word, hc]

theorem union_identifies (D : Design q N t K) (k : Fin K) (Y : Sector q (N-t))
    (T : Sector q t) (hc : (Y.val ∪ T.val).card = N)
    (hk : D.color ⟨Y.val ∪ T.val,hc⟩ = some k) : Y = survivor D k T := by
  have he : (⟨Y.val ∪ T.val,hc⟩ : Sector q N) = parent D k T :=
    (D.local_unique k T).choose_spec.2 _ ⟨hk, subset_union_right⟩
  apply Subtype.ext
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [Y.property, (survivor D k T).property])
  change (parent D k T).val \ T.val ⊆ Y.val
  rw [← he]
  intro a ha
  obtain ⟨hu,ht⟩ := mem_sdiff.mp ha
  exact (mem_union.mp hu).resolve_right ht

theorem split_word_proof (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool)
    (k : Fin K) (Y : Sector q (N-t)) (T : Sector q t) :
    splitLoss q N t fermion (word D ω k) Y T =
      if Y = survivor D k T then eta D ω fermion k T * scale (q.choose t) else 0 := by
  by_cases he : Y = survivor D k T
  · subst Y
    have hu := survivor_union D k T
    have hc : ((survivor D k T).val ∪ T.val).card = N := by
      rw [hu, (parent D k T).property]
    have hb : (⟨(survivor D k T).val ∪ T.val,hc⟩ : Sector q N) = parent D k T :=
      Subtype.ext hu
    unfold splitLoss
    rw [ite_eq_left rfl, dite_eq_left hc, hb]
    unfold word eta
    rw [ite_eq_left (parent_spec D k T).1]
    have hs : scale (classBlocks D k).card * scale (N.choose t) =
        scale (q.choose t) := by rw [scale_mul, class_count_proof]
    rw [← hs]
    ring
  · rw [ite_eq_right he]
    unfold splitLoss
    split
    next hc =>
      have h : D.color ⟨Y.val ∪ T.val,hc⟩ ≠ some k :=
        fun hk => he (union_identifies D k Y T hc hk)
      simp [word,h]
    next => rfl

theorem split_encode (x : Fin K → ℂ) (W : Fin K → Sector q N → ℂ)
    (fermion : Bool) (Y : Sector q (N-t)) (T : Sector q t) :
    splitLoss q N t fermion (encode W x) Y T =
      ∑ k, x k * splitLoss q N t fermion (W k) Y T := by
  by_cases h : (Y.val ∪ T.val).card = N
  · simp only [splitLoss, h, dite_eq_left, encode, sum_mul, mul_assoc]
  · simp [splitLoss, h]

end ParticleLoss.Nested
