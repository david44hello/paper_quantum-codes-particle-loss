/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Minimum
import Mathlib.Tactic

/-! # Freeing an index at a positive minimum -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

theorem rescale (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) {s : ℝ} (hs : ∑ i, a i = s)
    (hp : 0 < s) : Probability (fun i => a i / s) :=
  ⟨fun i => div_nonneg (ha i) hp.le, by rw [← sum_div, hs, div_self hp.ne']⟩

omit [Fintype J] in
theorem mix_scale (v : I → J → ℝ) (a : I → ℝ) (s : ℝ) (j : J) :
    mix v (fun i => a i / s) j = mix v a j / s := by
  simp only [mix_at, div_mul_eq_mul_div, sum_div]

omit [Fintype L] in
theorem has_positive (X : I → L → J → ℝ) (c : I → L) (w : I → ℝ)
    (h : Smallest X c w) (hp : 0 < cost (mix (chosen X c) w))
    (b : I → ℝ) (hb : mix (chosen X c) b = 0) (hn : ∃ i, b i ≠ 0) :
    ∃ i, 0 < b i := by
  by_contra! no
  obtain ⟨i,hi⟩ := hn
  have ha (j : I) : 0 ≤ -b j := neg_nonneg.mpr (no j)
  have hs : 0 < ∑ j, -b j :=
    sum_pos' (fun j _ => ha j) ⟨i,mem_univ _,lt_of_le_of_ne (ha i) (Ne.symm (neg_ne_zero.mpr hi))⟩
  have eq : mix (chosen X c) (fun j => -b j / ∑ l, -b l) = 0 := by
    funext j
    have he := congrFun hb j
    rw [mix_at,Pi.zero_apply] at he
    rw [mix_scale,mix_at,Pi.zero_apply]
    simp only [neg_mul,sum_neg_distrib,he,neg_zero,zero_div]
  have hle := h.2 c _ (rescale (fun j => -b j) ha rfl hs)
  rw [eq] at hle
  exact (not_lt.mpr hle) (by simpa [cost] using hp)

theorem step_size (w b : I → ℝ) (hw : Probability w) (hp : ∃ i, 0 < b i) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, 0 ≤ w i - a * b i) ∧ ∃ i, w i - a * b i = 0 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨l,hl,hm⟩ := (univ.filter fun j => 0 < b j).exists_min_image
    (fun j => w j / b j) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hb := (mem_filter.mp hl).2
  have hr := div_nonneg (hw.1 l) hb.le
  refine ⟨_,hr,?_,l,by rw [div_mul_cancel₀ _ hb.ne', sub_self]⟩
  intro j
  apply sub_nonneg.mpr
  by_cases hj : 0 < b j
  · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hj)).trans (hw.1 j)

theorem lower_cost (v : I → J → ℝ) (w b : I → ℝ) (hb : mix v b = 0)
    (a s : ℝ) (hs : 1 ≤ s) :
    cost (mix v (fun i => (w i - a * b i) / s)) ≤ cost (mix v w) := by
  apply sum_le_sum
  intro j _
  have he := congrFun hb j
  rw [mix_at,Pi.zero_apply] at he
  rw [mix_scale, mix_at, mix_at]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum,he,mul_zero,sub_zero]
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hs)

omit [Fintype L] in
/-- If a minimum is positive, a minimizing choice leaves an index unused. -/
theorem boundary_proof (X : I → L → J → ℝ) (hd : Fintype.card J < Fintype.card I)
    (c : I → L) (w : I → ℝ) (h : Smallest X c w) (hp : 0 < cost (mix (chosen X c) w)) :
    ∃ u, Smallest X c u ∧ ∃ i, u i = 0 := by
  obtain ⟨b,hb,hb0,hn⟩ := relation (chosen X c) hd
  obtain ⟨a,ha,hw,i,hi⟩ := step_size w b h.1 (has_positive X c w h hp b hb hn)
  let s := 1 - a * ∑ j, b j
  have hs : 1 ≤ s := by unfold s; linarith only [mul_nonpos_of_nonneg_of_nonpos ha hb0]
  have hsum : ∑ j, (w j - a * b j) = s := by
    rw [sum_sub_distrib,← Finset.mul_sum,h.1.2]
  refine ⟨_,⟨rescale _ hw hsum (zero_lt_one.trans_le hs),?_⟩,i,?_⟩
  · exact fun d u hu => (lower_cost _ w b hb a s hs).trans (h.2 d u hu)
  · exact div_eq_zero_iff.mpr (.inl hi)

end ParticleLoss.Balance
