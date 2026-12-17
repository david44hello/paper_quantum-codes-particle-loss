/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Boundary
import Mathlib.Tactic

/-! # Recoloring an unused index forces the minimum to vanish -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

theorem favorable [Nonempty L] (r : J → ℝ) (Y : L → J → ℝ) (hy : ∑ k, Y k = 0) :
    ∃ k, (∑ j, r j * Y k j) ≤ 0 := by
  by_contra! h
  have hp := sum_pos (s := univ) (fun k _ => h k) univ_nonempty
  rw [sum_comm] at hp
  have he (j : J) : ∑ k, Y k j = 0 := by
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun hy j
  simp only [← Finset.mul_sum, he, mul_zero, sum_const_zero, lt_self_iff_false] at hp

theorem quadratic (r y : J → ℝ) (a b : ℝ) :
    cost (fun j => a*r j + b*y j) =
    a^2 * cost r + b^2 * cost y + 2*a*b * (∑ j, r j * y j) := by
  unfold cost
  simp only [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem improve (r y : J → ℝ) (hp : 0 < cost r) (he : (∑ j, r j * y j) ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ cost (fun j => a*r j + b*y j) < cost r := by
  let D := cost r
  let B := cost y
  have hd : 0 < D := hp
  have hb : 0 ≤ B := cost_nonneg y
  have hs : 0 < B+D := by positivity
  refine ⟨B/(B+D), D/(B+D), by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div,div_self hs.ne']
  rw [quadratic]
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*(B/(B+D))*(D/(B+D)) by positivity) he
  apply lt_of_le_of_lt (add_le_of_nonpos_right h)
  change (B/(B+D))^2 * D + (D/(B+D))^2 * B < D
  calc
    _ = B*D/(B+D) := by field_simp
    _ < D := (div_lt_iff₀ hs).mpr (by nlinarith only [sq_pos_of_pos hd])

omit [Fintype J] [Fintype L] in
theorem recolor (X : I → L → J → ℝ) (c : I → L) (w : I → ℝ) (hw : Probability w)
    (i : I) (hi : w i = 0) (k : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    ∃ d u, Probability u ∧ mix (chosen X d) u =
      fun j => a * mix (chosen X c) w j + b * X i k j := by
  classical
  let d := fun l => if l = i then k else c l
  let u := fun l => a * w l + if l = i then b else 0
  refine ⟨d,u,⟨fun l => add_nonneg (mul_nonneg ha (hw.1 l)) (by split <;> simp [hb]),?_⟩,?_⟩
  · simp [u,sum_add_distrib,← Finset.mul_sum,hw.2,hs]
  funext j
  have aux (l : I) : w l * chosen X d l j = w l * chosen X c l j := by
    by_cases eq : l = i
    · simp [eq,hi]
    · simp [chosen,d,eq]
  simp only [mix_at,u,add_mul,mul_assoc,aux,sum_add_distrib,← Finset.mul_sum]
  simp [ite_mul,chosen,d]

/-- The zero-sum case of the colorful convex hull theorem. -/
theorem colorful_proof [Nonempty L] (X : I → L → J → ℝ)
    (hd : Fintype.card J < Fintype.card I) (hz : ∀ i, ∑ k, X i k = 0) :
    ∃ c w, Probability w ∧ mix (chosen X c) w = 0 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hd)
  obtain ⟨c,w,h⟩ := minimum_proof X
  rcases (cost_nonneg (mix (chosen X c) w)).eq_or_lt with he | hp
  · exact ⟨c,w,h.1,cost_zero _ he.symm⟩
  obtain ⟨u,hu,i,hi⟩ := boundary_proof X hd c w h hp
  have hp' := hp.trans_le (h.2 c u hu.1)
  obtain ⟨k,hk⟩ := favorable (mix (chosen X c) u) (X i) (hz i)
  obtain ⟨a,b,ha,hb,hs,hlt⟩ := improve _ _ hp' hk
  obtain ⟨d,v,hv,hve⟩ := recolor X c u hu.1 i hi k a b ha hb hs
  have hle := hu.2 d v hv
  rw [hve] at hle
  exact (not_lt.mpr hle hlt).elim

end ParticleLoss.Balance
