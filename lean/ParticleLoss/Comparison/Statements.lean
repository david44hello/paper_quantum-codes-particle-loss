/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Comparison.Estimate

@[expose] public section
noncomputable section

namespace ParticleLoss.Comparison
open Finset Nested Progression Rates
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

/-- The eight-mode example lies off the stated progression. -/
theorem outside : modulus 4 = 12 ∧ ¬ Nat.ModEq (modulus 4) 8 4 := by
  exact outside_proof

/-- Half the binary occupation distance, written using the two parts of
the symmetric difference. -/
theorem half_distance (D : Design q N t K) {B C : Sector q N}
    (hB : B ∈ blocks D) (hC : C ∈ blocks D) (h : B ≠ C) :
    t+1 ≤ ((B.val \ C.val).card + (C.val \ B.val).card) / 2 := by
  exact half_distance_proof D hB hC h

/-- Exact correction for rounding, including the half-loss endpoint. -/
theorem ceiling (D : Design q N t K) :
    (blocks D).card * N.choose t = K * q.choose t ∧
    rounded D = K ⌈/⌉ N.choose t ∧
    K ≤ N.choose t * rounded D ∧ N.choose t * rounded D < K + N.choose t ∧
    rounded D ≤ K := by
  exact ceiling_proof D

/-- At nine modes the rounded count is two and the nested size is four. -/
theorem nine (D : Design 9 3 1 4) : rounded D = 2 ∧ rounded D < 4 := by
  exact nine_proof D

/-- The rounded expression has the leading term of the nested size
divided by choose(N,t), with an explicit error bound. -/
theorem leading_comparison (D : Design q N t K) (hh : 2*t < N) (hq : shift N ≤ q) :
    0 < leading q N t ∧ 0 < N.choose t ∧
    |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q ∧
    |(rounded D : ℝ) / (leading q N t / N.choose t) - 1| ≤
      (errorConstant N t + N.choose t * ((N-t).factorial : ℝ)) / q := by
  exact leading_comparison_proof D hh hq

end ParticleLoss.Comparison
