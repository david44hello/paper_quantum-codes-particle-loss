/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Symmetric.Model
public import ParticleLoss.Spin.Statements
import Mathlib.Tactic

/-! # The two overlapping six-particle images -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Symmetric
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K M n r p : ℕ}

private theorem convert_root (m n : ℕ) :
    (Real.sqrt 6 : ℂ) * ((Real.sqrt (m:ℝ) : ℂ) * TwoMode.scale n) =
      (Real.sqrt (6*m/n : ℝ) : ℂ) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6),
    Complex.ofReal_div, Complex.ofReal_mul, div_eq_mul_inv, mul_assoc]
  rfl

theorem six_images (k : Fin 3) (b : Bool) : lossImage 6 (codeSix k) b = sixTable k b := by
  have c₁ : (Real.sqrt 6 : ℂ) * ((Real.sqrt 10 : ℂ) * TwoMode.scale 20) =
      (Real.sqrt 3 : ℂ) := by
    have e := convert_root 10 20
    norm_num at e
    exact e
  have c₂ : (Real.sqrt 6 : ℂ) * ((Real.sqrt 5 : ℂ) * TwoMode.scale 10) =
      (Real.sqrt 3 : ℂ) := by
    have e := convert_root 5 10
    norm_num at e
    exact e
  have c₃ : (Real.sqrt 6 : ℂ) * TwoMode.scale 10 = (Real.sqrt (3/5) : ℂ) := by
    convert convert_root 1 10 using 1 <;> norm_num
  have c₄ : (Real.sqrt 6 : ℂ) * (2 * TwoMode.scale 10) = (Real.sqrt (12/5) : ℂ) := by
    convert convert_root 4 10 using 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]
  funext i
  by_cases hi : i < 6
  · fin_cases k <;> cases b <;> interval_cases i <;>
      norm_num [lossImage, fock, slice, codeSix, sixTable, single, Nat.choose, c₁, c₂, c₃, c₄]
  · have z : Nat.choose (6-1) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    fin_cases k <;> cases b <;>
      simp [lossImage,fock,z,sixTable,single,show i ≠ 0 by omega,show i ≠ 1 by omega,
        show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]

theorem six_norms (k l : Fin 3) (b d : Bool) :
    (∑ i ∈ range 6, conj (lossImage 6 (codeSix k) b i) * lossImage 6 (codeSix l) d i) =
      if k = l ∧ b = d then 3 else 0 := by
  have h := Spin.spin_gram (by decide : 1 ≤ 6) examples.2.2.1
    (Spin.perfect_spin (by decide) rfl examples.2.2) k l b d
  have root : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat]
  calc
    _ = (6:ℂ) * pair (6-1) (slice d (codeSix l)) (slice b (codeSix k)) := by
      rw [pair,mul_sum]
      apply sum_congr rfl
      intro i _
      have w : (Real.sqrt ((6-1:ℕ).choose i : ℝ) : ℂ)^2 = weight (6-1) i := by
        rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
        rfl
      simp only [lossImage,fock,map_mul,Complex.conj_ofReal,Nat.cast_ofNat]
      rw [← w]
      linear_combination (Real.sqrt ((6-1:ℕ).choose i : ℝ) : ℂ)^2 *
        conj (slice b (codeSix k) i) * slice d (codeSix l) i * root
    _ = _ := by
      norm_num at h
      simpa only [and_comm] using h

end ParticleLoss.Symmetric
