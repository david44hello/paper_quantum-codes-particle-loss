/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Residual
import Mathlib.Tactic

/-! # The dimension bound and equality in the squared residual -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

variable {n N K : ℕ} {C : Encoder K} {G : Gram}

theorem pair_self_re (n : ℕ) (x : Word) :
    (pair n x x).re = ∑ i ∈ range (n+1), (n.choose i : ℝ) * Complex.normSq (x i) := by
  simp [pair, weight, mul_assoc, Complex.mul_conj, Complex.re_sum]

theorem pair_nonneg (n : ℕ) (x : Word) : 0 ≤ (pair n x x).re := by
  rw [pair_self_re]
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

theorem pair_vanish {x : Word} (h : (pair n x x).re = 0) (i : ℕ) (hi : i ≤ n) :
    x i = 0 := by
  rw [pair_self_re] at h
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (Nat.cast_nonneg (n.choose j)) (Complex.normSq_nonneg (x j)))).mp h
      i (mem_range.mpr (Nat.lt_succ_of_le hi))
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (by exact_mod_cast (Nat.choose_pos hi).ne'))

theorem mixed_re (n : ℕ) (S : Rows) :
    (mixed n S S).re =
      ∑ r ∈ range (n+1), ∑ b, (n.choose r : ℝ) * (pair (n+1) (S r b) (S r b)).re := by
  simp [mixed, weight, Complex.re_sum]

theorem mixed_nonneg (n : ℕ) (S : Rows) : 0 ≤ (mixed n S S).re := by
  rw [mixed_re]
  exact sum_nonneg fun r _ => sum_nonneg fun b _ =>
    mul_nonneg (Nat.cast_nonneg _) (pair_nonneg _ _)

theorem mixed_vanish {S : Rows} (h : mixed n S S = 0) (r : ℕ) (hr : r ≤ n)
    (b : Bool) (i : ℕ) (hi : i ≤ n+1) : S r b i = 0 := by
  have e : (mixed n S S).re = 0 := by rw [h]; rfl
  rw [mixed_re] at e
  have row := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun d _ =>
    mul_nonneg (Nat.cast_nonneg (n.choose a)) (pair_nonneg (n+1) (S a d))))).mp e
      r (mem_range.mpr (Nat.lt_succ_of_le hr))
  have val := (sum_eq_zero_iff_of_nonneg (fun d _ =>
    mul_nonneg (Nat.cast_nonneg (n.choose r)) (pair_nonneg (n+1) (S r d)))).mp row b (mem_univ _)
  exact pair_vanish ((mul_eq_zero.mp val).resolve_left (by exact_mod_cast (Nat.choose_pos hr).ne')) i hi

private theorem purity_pos (tr : G false false + G true true = 1) : 0 < (purity G).re := by
  have h : (purity G).re = ∑ b, ∑ d, Complex.normSq (G b d) := by
    simp [purity, Complex.mul_conj]
  rw [h]
  have nn := fun b => sum_nonneg (s := univ) (fun d _ => Complex.normSq_nonneg (G b d))
  refine lt_of_le_of_ne (sum_nonneg fun b _ => nn b) ?_
  intro bad
  have z (b : Bool) : G b b = 0 := by
    have e := (sum_eq_zero_iff_of_nonneg fun d _ => nn d).mp bad.symm b (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun d _ => Complex.normSq_nonneg (G b d))).mp e b (mem_univ _))
  simp [z] at tr

theorem flat_bound (hN : 2 ≤ N) (orth : Orthonormal N C) (h : Flat N C G) :
    2*K ≤ N := by
  obtain _ | _ | n := N
  · omega
  · omega
  by_cases hK : K = 0
  · omega
  have pos := purity_pos (flat_trace orth h ⟨0,Nat.pos_of_ne_zero hK⟩)
  have le := mixed_nonneg n (actual C - expected n G)
  rw [residual_eq h] at le
  have e : 0 ≤ (((n:ℝ)+2)/2 - K) * (purity G).re := by
    simpa [Complex.mul_re] using le
  have bound : (2:ℝ)*K ≤ n+2 := by linarith [nonneg_of_mul_nonneg_left e pos]
  exact_mod_cast bound

theorem one_loss_bound (hN : 2 ≤ N) (hC : Corrects N C) : 2*K ≤ N := by
  obtain ⟨G,h⟩ := recovery_flat hN hC
  exact flat_bound hN hC.1 h

theorem perfect_rows (eq : 2*K = n+2) (h : Flat (n+2) C G)
    (r : ℕ) (hr : r ≤ n) (b : Bool) (i : ℕ) (hi : i ≤ n+1) :
    survivor C (r+b.toNat) i = expected n G r b i := by
  have e : ((n:ℂ)+2)/2 - K = 0 := by
    have e' : (2:ℂ)*K = n+2 := by exact_mod_cast eq
    linear_combination -e' / 2
  have hz := residual_eq h
  rw [e, zero_mul] at hz
  exact sub_eq_zero.mp (mixed_vanish hz r hr b i hi)

end ParticleLoss.TwoMode
