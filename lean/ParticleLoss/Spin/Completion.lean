/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Complement
import Mathlib.Tactic

/-! # Trace preservation including the orthogonal complement -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

variable {C : Encoder K}

/-- One extra Kraus operator per survivor coordinate, with the unused
component sent to a fixed logical label. -/
def extra (n : ℕ) (C : Encoder K) (j : Fin K) : TwoMode.Recovery K (n+1) :=
  fun a k i => if k = j then (Real.sqrt (n.choose a : ℝ) : ℂ) * weight n i *
    rest n C a i else 0

theorem extra_pair (h : Flat (n+1) C half) (j : Fin K)
    (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) :
    (∑ a, ∑ k, extra n C j a k u * conj (extra n C j a k v)) =
      weight n u * weight n v * rest n C v u := by
  have term (a : Fin (n+1)) :
      (∑ k, extra n C j a k u * conj (extra n C j a k v)) =
        weight n u * weight n v *
          (weight n a * rest n C v a * conj (rest n C u a)) := by
    simp only [extra, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, map_mul,
      Complex.conj_ofReal, conj_weight, rest_conj]
    have root : (Real.sqrt (n.choose a : ℝ) : ℂ) * (Real.sqrt (n.choose a : ℝ) : ℂ) =
        weight n a := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
      rfl
    linear_combination weight n u * weight n v * rest n C a u * rest n C v a * root
  simp_rw [term]
  rw [← Finset.mul_sum, ← rest_pair h v u hv hu, pair]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => weight n i * rest n C v i * conj (rest n C u i)) _

theorem extra_vanish (h : Flat (n+1) C half) (j : Fin K) (a : Fin (n+1)) (b : Bool)
    (x k : Fin K) : TwoMode.amplitude (n+1) C (extra n C j) a b x k = 0 := by
  by_cases e : x = j
  · subst x
    simp only [TwoMode.amplitude,extra,↓reduceIte,mul_assoc]
    rw [← Finset.mul_sum]
    have hz := rest_action h a (Nat.le_of_lt_succ a.isLt) k b
    simp only [mul_assoc] at hz
    rw [hz, mul_zero]
  · simp [TwoMode.amplitude,extra,e]

private theorem root_two : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem main_pair (n : ℕ) (C : Encoder K) (i j : ℕ) :
    (∑ a, ∑ k, decoder n C a k i * conj (decoder n C a k j)) =
      weight (n+1) i * weight (n+1) j * (2 * survivor C j i) := by
  have e (a : Fin 2) (k : Fin K) :
      decoder n C a k i * conj (decoder n C a k j) =
      2 * weight (n+1) i * weight (n+1) j *
        (slice (bit a) (C k) j * conj (slice (bit a) (C k) i)) := by
    simp only [decoder, map_mul, Complex.conj_ofReal, conj_weight, starRingEnd_self_apply]
    linear_combination weight (n+1) i * weight (n+1) j * slice (bit a) (C k) j *
      conj (slice (bit a) (C k) i) * root_two
  have total : (∑ a : Fin 2, ∑ k, slice (bit a) (C k) j * conj (slice (bit a) (C k) i)) =
      survivor C j i := by
    rw [survivor_eq, Fin.sum_univ_two]
    simp [bit,slice,projector]
  simp_rw [e, ← Finset.mul_sum]
  rw [total]
  ring

theorem main_output (h : Flat (n+2) C half) (k l x y : Fin K) :
    (∑ a, ∑ b, amplitude (n+2) C (decoder n C) a b x k *
      conj (amplitude (n+2) C (decoder n C) a b y l)) =
        if x = k ∧ y = l then 1 else 0 := by
  simp_rw [decode_amplitude h]
  by_cases hx : x=k
  · subst x
    by_cases hy : y=l
    · subst y
      norm_num [Fin.sum_univ_two, bit, half, Complex.conj_ofReal]
      rw [show conj (2 : ℂ) = 2 from map_ofNat _ _]
      linear_combination root_two / 2
    · simp [Ne.symm hy,hy]
  · simp [Ne.symm hx,hx]

end ParticleLoss.Spin
