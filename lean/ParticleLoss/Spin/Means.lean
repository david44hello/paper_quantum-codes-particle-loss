/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Basis
import Mathlib.Tactic

/-! # Spin means and the one-particle marginal -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

theorem raising_pair (n : ℕ) (x : Word) :
    pair (n+1) (raising (n+1) x) x = ((n:ℂ)+1) * OneBody (n+1) x true false := by
  have e : raising (n+1) x = createX n (slice true x) := by
    funext i
    simp [raising,createX,slice]
  rw [e,createX_pair]
  rfl

theorem lowering_pair (n : ℕ) (x : Word) :
    pair (n+1) (lowering x) x = ((n:ℂ)+1) * OneBody (n+1) x false true :=
  createY_pair n x x

theorem axial_pair (n : ℕ) (x : Word) :
    pair (n+1) (axial (n+1) x) x =
      ((n:ℂ)+1)/2 * (OneBody (n+1) x false false - OneBody (n+1) x true true) := by
  have h : pair (n+1) (axial (n+1) x) x =
      (pair (n+1) (createX n x) x - pair (n+1) (createY (slice true x)) x)/2 := by
    unfold pair
    rw [← sum_sub_distrib, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    cases i with
    | zero => simp [axial,createX,createY]; ring
    | succ i =>
      simp only [axial,createX,createY,slice,Bool.toNat_true,Nat.succ_sub_one,Nat.cast_succ]
      ring
  rw [h,createX_pair,createY_pair]
  change (((n:ℂ)+1) * pair n x x - ((n:ℂ)+1)*pair n (slice true x) (slice true x))/2 =
    ((n:ℂ)+1)/2 * (pair n x x - pair n (slice true x) (slice true x))
  ring

theorem zero_iff (hN : 1 ≤ N) (x : Word) (hx : pair N x x = 1) :
    ZeroMean N x ↔ OneBody N x = half := by
  obtain _ | n := N
  · omega
  have tr : OneBody (n+1) x false false + OneBody (n+1) x true true = 1 :=
    (pair_split n x x).symm.trans hx
  have nz : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  unfold ZeroMean
  rw [raising_pair, lowering_pair, axial_pair]
  constructor
  · rintro ⟨sx,sy,sz⟩
    have xy := (div_eq_zero_iff.mp sx).resolve_right (by norm_num)
    have yx := (div_eq_zero_iff.mp sy).resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [← mul_add] at xy
    rw [← mul_sub] at yx
    have add := (mul_eq_zero.mp xy).resolve_left nz
    have sub := (mul_eq_zero.mp yx).resolve_left nz
    have diff := (mul_eq_zero.mp sz).resolve_left (div_ne_zero nz (by norm_num))
    funext b d
    cases b <;> cases d <;> simp only [half, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination (tr + diff)/2
    · linear_combination (add - sub)/2
    · linear_combination (add + sub)/2
    · linear_combination (tr - diff)/2
  · intro eq
    simp [eq,half]

theorem spin_iff_uniform (hN : 1 ≤ N) (C : Encoder K) :
    Anticoherent N C ↔ UniformMarginal N C := by
  exact ⟨fun h v hv => (zero_iff hN _ hv).mp (h v hv),
    fun h v hv => (zero_iff hN _ hv).mpr (h v hv)⟩

end ParticleLoss.Spin
