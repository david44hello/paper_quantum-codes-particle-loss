/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Colorful
import Mathlib.Tactic

/-! # Disjoint distributions with a common mean

Use one row per nonzero color, recording its difference from color zero.
Equal vector sums force equal masses because every input vector has mass one.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

def differences (p : I → E → ℝ) (r : ℕ) (i : I) (k : Fin (r+1)) (z : Fin r × E) : ℝ :=
  (if k = z.1.succ then p i z.2 else 0) - (if k = 0 then p i z.2 else 0)

def part (w : I → ℝ) (c : I → Fin K) (k : Fin K) (i : I) :=
  if c i = k then w i else 0

omit [Fintype I] [Fintype E] in
theorem sum_differences (p : I → E → ℝ) (r : ℕ) (i : I) :
    ∑ k, differences p r i k = 0 := by
  funext z
  simp [Finset.sum_apply,differences,sum_sub_distrib]

omit [Fintype E] in
theorem equal_means (p : I → E → ℝ) (r : ℕ) (c : I → Fin (r+1)) (w : I → ℝ)
    (hz : mix (chosen (differences p r) c) w = 0) (k : Fin (r+1)) :
    mix p (part w c k) = mix p (part w c 0) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    funext e
    have h := congrFun hz (j,e)
    rw [mix_at,Pi.zero_apply] at h
    simp only [chosen,differences,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sub_eq_zero] at h
    simpa only [mix_at,part,ite_mul,zero_mul] using h

theorem total (p : I → E → ℝ) (hp : ∀ i, Probability (p i)) (w : I → ℝ) :
    ∑ e, mix p w e = ∑ i, w i := by
  simp only [mix_at]
  rw [sum_comm]
  simp only [← Finset.mul_sum,fun i => (hp i).2,mul_one]

theorem masses (p : I → E → ℝ) (hp : ∀ i, Probability (p i))
    (r : ℕ) (c : I → Fin (r+1)) (w : I → ℝ) (hw : Probability w)
    (hm : ∀ k, mix p (part w c k) = mix p (part w c 0)) (l : Fin (r+1)) :
    ((r+1 : ℕ) : ℝ) * ∑ i, part w c l i = 1 := by
  have he (k : Fin (r+1)) : ∑ i, part w c k i = ∑ i, part w c l i := by
    rw [← total p hp,← total p hp (part w c l),hm k,hm l]
  have h : (∑ k, ∑ i, part w c k i) = 1 := by
    rw [sum_comm]
    simp [part,hw.2]
  simpa only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

/-- K disjoint distributions with identical loss means at the sharp count
threshold, including K=1 and allowing vanishing label probabilities. -/
theorem distributions_proof (p : I → E → ℝ) (hp : ∀ i, Probability (p i)) (hk : 0 < K)
    (hd : (K-1) * Fintype.card E < Fintype.card I) :
    ∃ μ : Fin K → I → ℝ, Balanced p μ := by
  cases K with
  | zero => omega
  | succ r =>
    have hc : Fintype.card (Fin r × E) < Fintype.card I := by
      simpa only [Fintype.card_prod,Fintype.card_fin,Nat.succ_sub_one] using hd
    obtain ⟨c,w,hw,hz⟩ := colorful_proof (differences p r) hc (sum_differences p r)
    have hm := equal_means p r c w hz
    let d := ((r+1 : ℕ) : ℝ)
    refine ⟨fun k i => d * part w c k i,?_,?_,?_⟩
    · intro k
      constructor
      · intro i
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        unfold part
        split
        · exact hw.1 _
        · exact le_rfl
      · rw [← Finset.mul_sum]
        exact masses p hp r c w hw hm k
    · intro k l h i
      by_cases he : c i = k
      · simp [part,he,h]
      · simp [part,he]
    · intro k l
      funext e
      have eq := congrFun ((hm k).trans (hm l).symm) e
      rw [mix_at,mix_at] at eq
      simp only [mix_at,mul_assoc,← Finset.mul_sum]
      exact congrArg (d * ·) eq

end ParticleLoss.Balance
