/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Model
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Minimization over all finite colorings and probability vectors -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

theorem compact_weights (I : Type) [Fintype I] :
    IsCompact {w : I → ℝ | Probability w} := by
  have eq : {w : I → ℝ | Probability w} =
      Set.Icc (0 : I → ℝ) 1 ∩ {w | ∑ i, w i = 1} := by
    ext w
    constructor
    · rintro ⟨hw,hs⟩
      exact ⟨⟨hw,fun i => (single_le_sum (f := w) (fun j _ => hw j)
        (mem_univ i)).trans_eq hs⟩,hs⟩
    · rintro ⟨⟨h,_⟩,hs⟩
      exact ⟨h,hs⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem fixed_min [Nonempty I] (v : I → J → ℝ) :
    ∃ w, Probability w ∧ ∀ u, Probability u → cost (mix v w) ≤ cost (mix v u) := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have ne : {w : I → ℝ | Probability w}.Nonempty := by
    refine ⟨(fun j => if i = j then 1 else 0), ?_, by simp⟩
    intro j
    by_cases he : i = j <;> simp [he]
  have hc : Continuous (fun w => cost (mix v w)) := by
    unfold cost mix
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨w,hw,h⟩ := (compact_weights I).exists_isMinOn ne hc.continuousOn
  exact ⟨w,hw,fun u hu => h hu⟩

/-- There is a global minimum over colorings and probability weights. -/
theorem minimum_proof [Nonempty I] [Nonempty L] (X : I → L → J → ℝ) :
    ∃ c w, Smallest X c w := by
  classical
  choose w hw hm using fun c : I → L => fixed_min (chosen X c)
  obtain ⟨c,_,h⟩ := univ.exists_min_image (fun c => cost (mix (chosen X c) (w c))) univ_nonempty
  exact ⟨c,w c,hw c,fun d u hu => (h d (mem_univ d)).trans (hm d u hu)⟩

omit [Fintype J] in
theorem mix_at (v : I → J → ℝ) (w : I → ℝ) (j : J) :
    mix v w j = ∑ i, w i * v i j := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem cost_nonneg (v : J → ℝ) : 0 ≤ cost v :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem cost_zero (v : J → ℝ) (h : cost v = 0) : v = 0 := by
  funext j
  have he : v j ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => v i ^ 2)
      (fun i _ => sq_nonneg _)).mp h j (mem_univ j)
  exact sq_eq_zero_iff.mp he

theorem relation (v : I → J → ℝ) (hd : Fintype.card J < Fintype.card I) :
    ∃ b, mix v b = 0 ∧ (∑ i, b i) ≤ 0 ∧ ∃ i, b i ≠ 0 := by
  have hn : ¬ LinearIndependent ℝ v := by
    intro h
    have hb := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at hb
    exact not_le.mpr hd hb
  obtain ⟨b,hb,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  by_cases h : (∑ i, b i) ≤ 0
  · exact ⟨b,hb,h,i,hi⟩
  · exact ⟨fun j => -b j,by simp only [mix,neg_smul,sum_neg_distrib,hb,neg_zero],
      by rw [sum_neg_distrib]; linarith, i, neg_ne_zero.mpr hi⟩

end ParticleLoss.Balance
