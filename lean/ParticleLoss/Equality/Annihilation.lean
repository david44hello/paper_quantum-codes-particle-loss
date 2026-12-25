/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Balance
import Mathlib.Tactic

/-! # Occupation coefficients and the annihilation Gram matrix -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Occ q N → ℂ}

theorem ways_singleton (B : Multiset (Fin q)) (i : Fin q) :
    ways B (mode i).toMultiset = B.count i := by
  have base : ways B 0 = 1 := by simp [ways]
  simpa [base, mode_value] using ways_out B 0 i

theorem annihilate_entry (v : Occ q N → ℂ) (i : Fin q)
    (Y : Occ q (N-1)) (B : Occ q N) (hB : Y.toMultiset + {i} = B.toMultiset) :
    annihilate v i Y = (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) * v B := by
  have hN : 0 < N := by
    have hs := congrArg Multiset.card hB
    simp only [Multiset.card_add, Multiset.card_singleton, Sym.card_coe] at hs
    omega
  have ne : (Real.sqrt (N:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [annihilate, split_coeff v Y (mode i) B hB, ways_singleton, Nat.choose_one_right,
    Real.sqrt_div (by positivity), Complex.ofReal_div]
  field_simp

theorem annihilation_gram (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (k l : Fin K) (i j : Fin q) :
    (∑ Y, conj (annihilate (W k) i Y) * annihilate (W l) j Y) =
      if i = j ∧ k = l then (N:ℂ) / q else 0 := by
  have hc := (balance hq hN h eq).1 l k (mode j) (mode i)
  calc
    _ = (N:ℂ) * marginal (splitLoss q N 1 (W l)) (splitLoss q N 1 (W k))
        (mode j) (mode i) := by
      rw [marginal, Finset.mul_sum]
      apply sum_congr rfl
      intro Y _
      rw [annihilate, annihilate, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast,
        mul_comm (conj _)]
    _ = _ := by
      simp only [hc, (mode_bijective q).1.eq_iff, eq_comm (a := j) (b := i),
        eq_comm (a := l) (b := k)]
      by_cases e : i = j <;> by_cases d : k = l <;> simp [e, d, div_eq_mul_inv]

end ParticleLoss.Equality
