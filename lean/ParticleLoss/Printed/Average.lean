/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Moments
import Mathlib.Tactic

/-! # Agreement with the maximally mixed state on all normal moments -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

theorem average_add (M : ℕ) (f g : Word → ℂ) :
    average M (fun v => f v + g v) = average M f + average M g := by
  simp only [average,mul_add,sum_add_distrib]

theorem average_mul (M : ℕ) (c : ℂ) (f : Word → ℂ) :
    average M (fun v => c * f v) = c * average M f := by
  unfold average
  simp_rw [mul_left_comm (weight M _) c,← Finset.mul_sum]
  ring

theorem full_average (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    average M (fun x => reduced M M x a b) = ((M:ℂ)+1)⁻¹ * delta M a b := by
  unfold average
  congr 1
  have entry (i : ℕ) : reduced M M (delta M i) a b =
      delta M i a * conj (delta M i b) := by simp [reduced,pair,window,weight]
  simp_rw [entry]
  rw [sum_eq_single a]
  · by_cases ab : a = b
    · subst b
      simp only [delta,↓reduceIte, map_inv₀,conj_weight,← mul_assoc,
        mul_inv_cancel₀ (weight_ne ha),one_mul]
    · simp [delta,ab]
  · intro i _ ne
    simp [delta,ne]
  · simp [ha]

theorem average_reduced (hp : p ≤ M) (a b : ℕ) (ha : a ≤ p) (hb : b ≤ p) :
    average M (fun x => reduced M p x a b) = ((p:ℂ)+1)⁻¹ * delta p a b := by
  induction hp using Nat.decreasingInduction generalizing a b with
  | self => exact full_average M a b ha hb
  | of_succ k hk ih =>
    have step : (fun x => reduced M k x a b) =
        (fun x => reduced M (k+1) x a b + reduced M (k+1) x (a+1) (b+1)) :=
      funext (fun x => reduce_step hk x a b)
    rw [step, average_add, ih a b (by omega) (by omega), ih (a+1) (b+1) (by omega) (by omega),
      ← mul_add, delta_split k a b ha, Nat.cast_succ, show (k:ℂ)+1+1=k+2 by ring]
    have ne : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    have ne' : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    field_simp

theorem moment_average {x : Word} {f : Word → ℂ} (hp : p ≤ M)
    (uniform : Uniform M p x) (normal : Normal M p f) : f x = average M f := by
  induction normal with
  | entry r a b hr ha hb =>
    exact (lower_marginals hp uniform r hr a ha b hb).trans
      (average_reduced (hr.trans hp) a b ha hb).symm
  | add _ _ ih ig =>
    rw [average_add]
    exact congrArg₂ (· + ·) ih ig
  | mul c _ ih =>
    rw [average_mul]
    exact congrArg (c*·) ih

end ParticleLoss.Printed
