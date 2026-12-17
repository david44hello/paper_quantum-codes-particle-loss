/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Balance
import Mathlib.Tactic

/-! # Recovery for saturated orthogonal loss images -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

variable {n K : ℕ} {C : Encoder K}

def half : Gram := fun b d => if b = d then 1/2 else 0

def bit (a : Fin 2) : Bool := decide (a = 1)

def decoder (n : ℕ) (C : Encoder K) : Recovery K 2 :=
  fun a k i => (Real.sqrt 2 : ℂ) * weight (n+1) i * conj (slice (bit a) (C k) i)

private theorem root_two : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem decoder_complete (eq : 2*K = n+2) (h : Flat (n+2) C half)
    (i j : ℕ) (hi : i < n+2) (hj : j < n+2) :
    (∑ a, ∑ k, decoder n C a k i * conj (decoder n C a k j)) =
      if i = j then weight (n+1) i else 0 := by
  have e (a : Fin 2) (k : Fin K) :
      decoder n C a k i * conj (decoder n C a k j) =
      2 * weight (n+1) i * weight (n+1) j *
        (slice (bit a) (C k) j * conj (slice (bit a) (C k) i)) := by
    simp only [decoder, map_mul, Complex.conj_ofReal, conj_weight, starRingEnd_self_apply]
    linear_combination weight (n+1) i * weight (n+1) j * slice (bit a) (C k) j *
      conj (slice (bit a) (C k) i) * root_two
  have s : (∑ a : Fin 2, ∑ k, slice (bit a) (C k) j * conj (slice (bit a) (C k) i)) =
      survivor C j i := by
    rw [survivor_eq, Fin.sum_univ_two]
    simp [bit, slice, projector]
  simp_rw [e, ← mul_sum]
  rw [s, uniform_survivor eq h (fun _ _ => rfl) j i (by omega) (by omega)]
  by_cases ij : i = j
  · subst j
    simp only [delta, ↓reduceIte]
    have ne := weight_ne (show i ≤ n+1 by omega)
    field_simp
  · simp [delta,ij,Ne.symm ij]

theorem decode_amplitude (h : Flat (n+2) C half) (a : Fin 2) (b : Bool) (x k : Fin K) :
    amplitude (n+2) C (decoder n C) a b x k =
      (Real.sqrt 2 : ℂ) * (if k = x then half b (bit a) else 0) := by
  rw [← h k x b (bit a)]
  simp only [amplitude, decoder, pair, show n+2-1 = n+1 by omega, mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem recover_uniform (eq : 2*K = n+2) (h : Flat (n+2) C half)
    (supp : ∀ k i, n+2 < i → C k i = 0) :
    Corrects (n+2) C := by
  have ortho (k l : Fin K) :
      pair (n+2) (C k) (C l) = if k=l then 1 else 0 := by
    rw [pair_split]
    have a := h k l false false
    have b := h k l true true
    simp only [show n+2-1 = n+1 by omega] at a b
    rw [a,b]
    split <;> norm_num [half]
  refine ⟨⟨supp,ortho⟩,2,decoder n C,?_,?_⟩
  · exact fun i hi j hj => decoder_complete eq h i j hi hj
  · intro k l x y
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

end ParticleLoss.TwoMode
