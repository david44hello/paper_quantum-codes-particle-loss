/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Model
public import ParticleLoss.Symmetric.Statements
import Mathlib.Tactic

/-! # Moments in normalized occupation coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

theorem factorial_choice (r a : ℕ) (ha : a ≤ r) :
    factorials r a * r.choose a = r.factorial := by
  rw [mul_comm,factorials, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial ha]

private theorem combine_sqrt (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    (Real.sqrt ((factorials r a * factorials r b : ℕ) : ℝ) : ℂ) *
      ((Real.sqrt (r.choose b : ℝ) : ℂ) * (Real.sqrt (r.choose a : ℝ) : ℂ)) =
        (r.factorial:ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), ← Nat.cast_mul, ← Nat.cast_mul,
    mul_comm (r.choose b),mul_mul_mul_comm,factorial_choice r a ha,factorial_choice r b hb,
    Nat.cast_mul, Real.sqrt_mul_self (by positivity),Complex.ofReal_natCast]

theorem annihilation_moment (hr : r ≤ M) (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) (x : Word) :
    pair (M-r) (annihilate M r b x) (annihilate M r a x) =
      (M.choose r : ℂ) * (Real.sqrt ((factorials r a * factorials r b : ℕ) : ℝ) : ℂ) *
        rho M r x b a := by
  have pos := Nat.descFactorial_pos.mpr hr
  unfold annihilate rho reduced
  rw [pair_scale_left, pair_scale_right, Complex.conj_ofReal, mul_comm (pair _ _ _),
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    Complex.ofReal_natCast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  conv_rhs =>
    rw [← mul_assoc, mul_assoc (M.choose r : ℂ), combine_sqrt r a b ha hb]
  ring

theorem letters_size (s : Index j) : (letters j s.1).length = j-1 := by
  simp only [letters,List.length_append,List.length_replicate]
  omega

theorem letters_count (s : Index j) : (letters j s.1).count true = s.1.val := by
  simp [letters,List.count_replicate]

theorem degree_out (hj : 1 ≤ j) (s : Index j) :
    3*j + (letters j s.1).length = out j := by
  rw [letters_size,out]
  omega

theorem factor_ne (hj : 1 ≤ j) : factor j ≠ 0 := by
  have a : 0 < (4*j).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
  have b : 0 < (out j).descFactorial (j-1) :=
    Nat.descFactorial_pos.mpr (by unfold out; omega)
  unfold factor TwoMode.scale
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))

theorem pair_create (n : ℕ) (b : Bool) (x y : Word) :
    pair (n+1) x (create n b y) = ((n:ℂ)+1) * pair n (slice b x) y := by
  cases b
  · exact pair_createX n x y
  · exact pair_createY n x y

theorem create_pair (n : ℕ) (b : Bool) (x y : Word) :
    pair (n+1) (create n b x) y = ((n:ℂ)+1) * pair n x (slice b y) := by
  cases b
  · exact createX_pair n x y
  · exact createY_pair n x y

theorem slice_shift (b : Bool) (x : Word) (a : ℕ) :
    slice b (window x a) = window x (a+b.toNat) := by
  cases b
  · rfl
  · exact slice_window x a

end ParticleLoss.Printed
