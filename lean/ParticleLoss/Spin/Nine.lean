/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Basis
import Mathlib.Tactic

/-! # A four-dimensional code at nine particles -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

/-- Expand Pascal's row once for all pairs of loss images. -/
private theorem pair_eight (x y : Word) :
    pair 8 x y =
      x 0 * conj (y 0) + 8*x 1 * conj (y 1) + 28*x 2 * conj (y 2) +
      56*x 3 * conj (y 3) + 70*x 4 * conj (y 4) + 56*x 5 * conj (y 5) +
      28*x 6 * conj (y 6) + 8*x 7 * conj (y 7) + x 8 * conj (y 8) := by
  norm_num [pair, sum_range_succ, weight, Nat.choose]

/-- Equal diagonal Gram entries and zero mixed terms before normalization. -/
private theorem raw_gram {a b : ℂ} (ca : conj a = a) (cb : conj b = b)
    (sa : a^2 = 5) (sb : b^2 = 7) (k l : Fin 4) (u v : Bool) :
    pair 8 (slice u (rawNine a b k)) (slice v (rawNine a b l)) =
      if k = l ∧ u = v then 336 else 0 := by
  rw [pair_eight]
  fin_cases k <;> fin_cases l <;> cases u <;> cases v <;>
    norm_num [slice, rawNine, ca, cb,
      Complex.conj_I, show conj (14:ℂ) = 14 from map_ofNat _ _] <;>
    ring_nf <;> norm_num [sa,sb,Complex.I_sq] <;> ring

private theorem root_sq (x : ℕ) : (Real.sqrt (x:ℝ) : ℂ)^2 = x := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem nine_flat : Flat 9 codeNine half := by
  intro k l u v
  let a : ℂ := (Real.sqrt 5 : ℂ)
  let b : ℂ := (Real.sqrt 7 : ℂ)
  let c := TwoMode.scale 672
  have gram := raw_gram (a := a) (b := b) (by simp [a]) (by simp [b])
    (by simpa [a] using root_sq 5) (by simpa [b] using root_sq 7) k l u v
  have norm : c * conj c = (672:ℂ)⁻¹ := by
    rw [show conj c = c by simp [c, TwoMode.scale]]
    change ParticleLoss.scale 672 * ParticleLoss.scale 672 = (672:ℂ)⁻¹
    simpa only [Nat.cast_ofNat] using Nested.scale_sq 672
  change pair 8 (fun i => c * slice u (rawNine a b k) i)
    (fun i => c * slice v (rawNine a b l) i) = _
  rw [pair_scale_left, pair_scale_right,gram,mul_left_comm,norm]
  by_cases h : k = l <;> by_cases e : u = v <;> norm_num [half,h,e]

theorem nine_support (k : Fin 4) (i : ℕ) (hi : 9 < i) : codeNine k i = 0 := by
  simp [codeNine,rawNine,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
    show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,
    show i ≠ 7 by omega,show i ≠ 8 by omega,show i ≠ 9 by omega]

end ParticleLoss.Spin
