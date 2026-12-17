/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Separated.Loss
public import ParticleLoss.Balance.Statements
public import ParticleLoss.RecoveryCriterion.Statements
import Mathlib.Tactic

/-! # A common code for both square-free statistics -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Separated
open Finset Nested Balance
open scoped ComplexConjugate
variable {q N t K : ℕ} {F : Finset (Sector q N)}

theorem support (μ : Fin K → F → ℝ) (k : Fin K) : Supported F (encoder F μ k) := by
  intro B h
  rw [encoder,dite_eq_right h]

theorem weight {μ : Fin K → F → ℝ} (h : Balanced (prob F t) μ)
    (k l : Fin K) (B : F) :
    encoder F μ k B.val * conj (encoder F μ l B.val) =
      if k = l then (μ k B : ℂ) else 0 := by
  simp only [encoder,dite_eq_left B.property,Complex.conj_ofReal,← Complex.ofReal_mul]
  by_cases e : k = l
  · subst l
    rw [ite_eq_left rfl,Real.mul_self_sqrt ((h.1 k).1 B)]
  · rw [ite_eq_right e]
    rcases mul_eq_zero.mp (h.2.1 k l e B) with he | he <;> simp [he]

theorem orthogonal_proof {μ : Fin K → F → ℝ} (h : Balanced (prob F t) μ) :
    Orth (encoder F μ) := by
  intro k l
  let f := fun B => encoder F μ k B * conj (encoder F μ l B)
  have he : ∑ B ∈ F, f B = ∑ B, f B := by
    apply sum_subset (subset_univ F)
    intro B _ hb
    simp only [f,support μ k B hb,zero_mul]
  change (∑ B, f B) = _
  rw [← he,← Finset.sum_coe_sort]
  change (∑ B : F, encoder F μ k B.val * conj (encoder F μ l B.val)) = _
  simp_rw [weight h]
  by_cases e : k = l
  · simp only [ite_eq_left e,← Complex.ofReal_sum,(h.1 k).2,Complex.ofReal_one]
  · simp [e]

theorem common_proof (ht : t ≤ N) (hs : Packing F t) (fermion : Bool)
    {μ : Fin K → F → ℝ} (h : Balanced (prob F t) μ) (k : Fin K) :
    Common (splitLoss q N t fermion) (encoder F μ)
      (fun T U => if T = U then (mix (prob F t) (μ k) T : ℂ) else 0) := by
  intro l j T U
  rw [loss_matrix_proof ht hs fermion (support μ l) (support μ j) T U]
  simp_rw [weight h]
  by_cases e : l = j
  · subst j
    rw [ite_eq_left rfl,← h.2.2 l k]
    by_cases eq : T = U
    · rw [ite_eq_left eq,ite_eq_left eq,Balance.mix_at,Complex.ofReal_sum]
      apply sum_congr rfl
      intro B _
      rw [ite_eq_left rfl,Complex.ofReal_mul,mul_comm]
    · rw [ite_eq_right eq,ite_eq_right eq]
  · simp [e]

theorem count (ht : t ≤ N) (hf : F.Nonempty) :
    0 < F.card ⌈/⌉ q.choose t ∧
      (F.card ⌈/⌉ q.choose t - 1) * Fintype.card (Sector q t) < Fintype.card F := by
  have hF := card_pos.mpr hf
  obtain ⟨B,_⟩ := hf
  have hq : N ≤ q := by simpa only [B.property, Fintype.card_fin] using card_le_univ B.val
  have hd := Nat.choose_pos (ht.trans hq)
  have hp : 0 < F.card ⌈/⌉ q.choose t := by
    rw [← not_le,ceilDiv_le_iff_le_mul hd,mul_zero,not_le]
    exact hF
  refine ⟨hp,?_⟩
  rw [Fintype.card_coe,sector_card,mul_comm,← not_le,← ceilDiv_le_iff_le_mul hd]
  omega

/-- The general cap-one guarantee, without a nested design.
The same nonnegative words work for hard-core bosons and fermions. -/
theorem guarantee_proof (ht : t ≤ N) (hf : F.Nonempty) (hs : Packing F t) :
    0 < F.card ⌈/⌉ q.choose t ∧
    ∃ μ : Fin (F.card ⌈/⌉ q.choose t) → F → ℝ, Balanced (prob F t) μ ∧
      (∀ k, Supported F (encoder F μ k)) ∧
      ∀ fermion : Bool, Corrects (splitLoss q N t fermion) (encoder F μ) := by
  obtain ⟨hk,hd⟩ := count ht hf
  obtain ⟨μ,h⟩ := distributions (prob F t) (probabilities_proof ht) hk hd
  refine ⟨hk,μ,h,support μ,fun fermion => ?_⟩
  exact RecoveryCriterion.common_corrects hk (SquareFree.normalized_split ht fermion)
    (orthogonal_proof h) (common_proof ht hs fermion h ⟨0,hk⟩)

end ParticleLoss.Separated
