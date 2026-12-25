/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Words
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

theorem decode_entry (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool)
    (v : Sector q (N-t) → Sector q t → ℂ) (S : Sector q t) (k : Fin K) (T : Sector q t) :
    decode (decoder D ω fermion) v S k T =
      conj (eta D ω fermion k S) * v (survivor D k S) T := by
  simp [decode, decoder, ite_mul]

theorem conj_eta_mul (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω)
    (fermion : Bool) (k : Fin K) (T : Sector q t) :
    conj (eta D ω fermion k T) * eta D ω fermion k T = 1 := by
  rw [mul_comm, eta_unit D hω]

theorem column_pair (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (k : Fin K) (T : Sector q t)
    (Z : Sector q (N-t)) :
    (∑ S, ∑ j, decoder D ω fermion S j (survivor D k T) *
      conj (decoder D ω fermion S j Z)) = if survivor D k T = Z then 1 else 0 := by
  simp only [decoder, survivor_eq_iff, ite_and, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte]
  by_cases h : survivor D k T = Z
  · subst Z
    simp [conj_eta_mul D hω]
  · simp [h, Ne.symm h]

theorem unitary_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    TP (decoder D ω fermion) ∧ ∀ T S k l,
      (∑ Y, decoder D ω fermion T k Y * conj (decoder D ω fermion S l Y)) =
        if k = l ∧ T = S then 1 else 0 := by
  constructor
  · intro Y Z
    have h := column_pair D hω fermion (lookup D Y).1 (lookup D Y).2 Z
    rwa [survivor_lookup] at h
  · intro T S k l
    simp only [decoder, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, survivor_eq_iff]
    by_cases h : k = l ∧ T = S
    · obtain ⟨rfl,rfl⟩ := h
      simp [conj_eta_mul D hω]
    · simp [h]

theorem decoded_word (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (S : Sector q t) (k l : Fin K) (T : Sector q t) :
    decode (decoder D ω fermion) (splitLoss q N t fermion (word D ω l)) S k T =
      if k = l ∧ S = T then scale (q.choose t) else 0 := by
  simp only [decode_entry, split_word_proof, survivor_eq_iff]
  by_cases h : k = l ∧ S = T
  · obtain ⟨rfl,rfl⟩ := h
    simp [← mul_assoc, conj_eta_mul D hω]
  · simp [h]

theorem factor_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (x : Fin K → ℂ) (S : Sector q t)
    (k : Fin K) (T : Sector q t) :
    decode (decoder D ω fermion) (splitLoss q N t fermion (encode (word D ω) x)) S k T =
      if S = T then x k * scale (q.choose t) else 0 := by
  rw [decode_entry, split_encode, mul_sum]
  have h (l : Fin K) :
      conj (eta D ω fermion k S) *
        (x l * splitLoss q N t fermion (word D ω l) (survivor D k S) T) =
      x l * (if k = l ∧ S = T then scale (q.choose t) else 0) := by
    rw [mul_left_comm, ← decode_entry, decoded_word D hω]
  simp_rw [h]
  by_cases hst : S = T <;> simp [hst, mul_ite]

theorem recover_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Recovers (splitLoss q N t fermion) (word D ω) (decoder D ω fermion) := by
  refine ⟨(unitary_proof D hω fermion).1, ?_⟩
  intro k l x y
  by_cases hx : x = k
  · subst x
    by_cases hy : y = l
    · subst y
      simp only [decoded_word D hω, true_and, ↓reduceIte]
      simp [ite_mul, normalized _ (dimension_proof D).2.1]
    · simp [decoded_word D hω, hy]
  · simp [decoded_word D hω, hx]

theorem nested_code_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Corrects (splitLoss q N t fermion) (word D ω) ∧
    K * q.choose t = q.choose (N-t) := by
  exact ⟨⟨orthogonal_proof D hω, Sector q t, inferInstance, decoder D ω fermion,
    recover_proof D hω fermion⟩, (dimension_proof D).2.2⟩

theorem flat_marginal_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Common (splitLoss q N t fermion) (word D ω)
      (fun T S => if T = S then (q.choose t : ℂ)⁻¹ else 0) := by
  intro k l T S
  simp only [marginal, split_word_proof, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, survivor_eq_iff]
  by_cases h : k = l ∧ T = S
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self, ↓reduceIte, map_mul, conj_scale]
    rw [mul_mul_mul_comm, eta_unit D hω, one_mul, scale_sq]
  · by_cases hk : k = l
    · have ht : T ≠ S := fun ht => h ⟨hk,ht⟩
      simp [ht,hk]
    · simp [hk]

end ParticleLoss.Nested
