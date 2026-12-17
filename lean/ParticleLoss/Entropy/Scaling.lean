/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Entropy.Count
import Mathlib.Tactic

/-! # Entropy of a repeated, rescaled spectrum -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Entropy
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

theorem group_sum (a : A → ℝ) (S : Finset ℝ) (h : ∀ i, a i ∈ S) (f : ℝ → ℝ) :
    ∑ i, f (a i) = ∑ r ∈ S, ((univ.filter fun i => a i = r).card : ℝ) * f r := by
  symm
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_fiberwise_of_maps_to' (s := univ) (t := S) (g := a) (fun i _ => h i) f)

theorem scalar_log (x : ℝ) (k : ℝ) (hk : k ≠ 0) :
    k * Real.negMulLog (x / k) = Real.negMulLog x + x * Real.log k := by
  rw [div_eq_mul_inv, Real.negMulLog_mul]
  simp only [Real.negMulLog, Real.log_inv]
  field_simp

theorem scaled_group [DecidableEq A] (M : Matrix A A ℂ) (h : M.IsHermitian)
    (S : Finset ℝ) (k : ℝ) (hk : k ≠ 0) (hs : ∀ i, h.eigenvalues i * k ∈ S) :
    entropy M = ∑ r ∈ S, (mult M ((r : ℂ) / (k : ℂ)) : ℝ) * Real.negMulLog (r/k) := by
  have hw := group_sum (fun i => h.eigenvalues i * k) S hs (fun r => Real.negMulLog (r/k))
  rw [sum_formula M h]
  simpa only [mul_div_cancel_right₀ _ hk, ← Complex.ofReal_div, Entropy.count M h,
    eq_div_iff hk] using hw

/-- Repeating a spectrum K times and dividing by K adds log K to entropy.
Zero multiplicities of the two matrices are allowed to differ. -/
theorem repeat_entropy [DecidableEq A] [DecidableEq E] (M : Matrix A A ℂ) (B : Matrix E E ℂ)
    (hm : M.IsHermitian) (hb : Density B) (hp : 0 < K)
    (hs : ∀ r : ℝ, r ≠ 0 → mult M ((r : ℂ) / K) = mult B r * K) :
    entropy M = entropy B + Real.log K := by
  let a := hm.eigenvalues
  let b := hb.1.1.eigenvalues
  let S := univ.image (fun i => a i * (K : ℝ)) ∪ univ.image b
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have ha (i : A) : hm.eigenvalues i * (K : ℝ) ∈ S :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have ht (i : E) : b i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  calc
    _ = ∑ r ∈ S, (mult M ((r : ℂ) / K) : ℝ) * Real.negMulLog (r/K) := by
      simpa only [Complex.ofReal_natCast] using scaled_group M hm S K hk ha
    _ = ∑ r ∈ S, ((univ.filter fun i => b i = r).card : ℝ) *
        (Real.negMulLog r + r * Real.log K) := by
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r = 0
      · simp [hr]
      rw [hs r hr, Nat.cast_mul, mul_assoc, scalar_log _ _ hk, Entropy.count B hb.1.1]
    _ = ∑ i, (Real.negMulLog (b i) + b i * Real.log K) :=
      (group_sum b S ht (fun r => Real.negMulLog r + r * Real.log K)).symm
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, show ∑ i, b i = 1 from (probabilities B hb).2,
        one_mul, sum_formula B hb.1.1]

end ParticleLoss.Entropy
