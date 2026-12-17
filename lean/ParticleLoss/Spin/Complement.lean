/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Basis
import Mathlib.Tactic

/-! # The unused part of the survivor space -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

variable {C : Encoder K}

/-- Twice the survivor sum is the projection onto the orthogonal loss
images. Subtract it from the weighted identity kernel. -/
def rest (n : ℕ) (C : Encoder K) (r : ℕ) : Word :=
  fun i => delta n r i - 2 * survivor C r i

theorem rest_conj (n : ℕ) (C : Encoder K) (r i : ℕ) :
    conj (rest n C r i) = rest n C i r := by
  have h : conj (survivor C r i) = survivor C i r := kernel_conj _ _ _
  simp only [rest,map_sub,map_mul,h,map_ofNat]
  by_cases e : r = i
  · simp [delta,e]
  · simp [delta,e,Ne.symm e]

theorem image_gram (h : Flat (n+1) C half) (k l : Fin K × Bool) :
    pair n (slice k.2 (C k.1)) (slice l.2 (C l.1)) = if k = l then 1/2 else 0 := by
  have he := h k.1 l.1 k.2 l.2
  simpa only [Nat.add_sub_cancel,half, ← ite_and, ← Prod.ext_iff] using he

theorem survivor_pair (h : Flat (n+1) C half) (i j : ℕ) :
    pair n (survivor C i) (survivor C j) = survivor C i j * (1/2) := by
  unfold survivor
  rw [kernel_row]
  simp only [image_gram h,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [kernel,Finset.sum_mul]

theorem rest_pair (h : Flat (n+1) C half) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    pair n (rest n C i) (rest n C j) = rest n C i j := by
  have symm : conj (survivor C j i) = survivor C i j := kernel_conj _ _ _
  unfold rest
  rw [pair_sub, pair_delta _ hj, pair_scale_right, delta_pair _ hi, symm,
    pair_scale_left, pair_delta _ hj, pair_scale_left, pair_scale_right, survivor_pair h,
    map_ofNat]
  ring

theorem survivor_action (h : Flat (n+1) C half) (r : ℕ) (k : Fin K) (b : Bool) :
    (∑ i ∈ range (n+1), weight n i * survivor C r i * slice b (C k) i) =
      slice b (C k) r * (1/2) := by
  let v : Fin K × Bool → Word := fun p => slice p.2 (C p.1)
  calc
    _ = ∑ p, v p r * pair n (v (k,b)) (v p) := by
      change (∑ i ∈ range (n+1), weight n i * kernel v r i * v (k,b) i) = _
      simp only [kernel,pair,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      have he (p) : pair n (v (k,b)) (v p) = if (k,b) = p then 1/2 else 0 :=
        image_gram h (k,b) p
      simp only [he, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      rfl

theorem rest_action (h : Flat (n+1) C half) (r : ℕ) (hr : r ≤ n) (k : Fin K) (b : Bool) :
    (∑ i ∈ range (n+1), weight n i * rest n C r i * slice b (C k) i) = 0 := by
  have de : (∑ i ∈ range (n+1), weight n i * delta n r i * slice b (C k) i) =
      slice b (C k) r := by
    simpa [pair,delta, mul_comm,mul_left_comm,mul_assoc, apply_ite] using
      pair_delta (slice b (C k)) hr
  simp only [rest,mul_sub,sub_mul,sum_sub_distrib,de]
  simp_rw [mul_left_comm (weight n _) (2:ℂ), mul_assoc (2:ℂ)]
  rw [← Finset.mul_sum, survivor_action h]
  ring

end ParticleLoss.Spin
