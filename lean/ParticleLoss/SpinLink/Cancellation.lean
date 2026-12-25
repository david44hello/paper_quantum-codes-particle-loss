/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinLink.Model
public import ParticleLoss.Printed.Statements
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Cancellation of the common coherent polynomial factor -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinLink
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open ParticleLoss.SpinProjector ParticleLoss.DecoderChange
open scoped ComplexConjugate
variable {n N K j : ℕ}

theorem extract (c : Fin n → ℂ)
    (h : ∀ a : ℕ, (∑ i, c i * (a:ℂ)^i.val) = 0) (i : Fin n) : c i = 0 := by
  have he : (∑ i, Polynomial.C (c i) * Polynomial.X ^ i.val) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨a,rfl⟩
    change Polynomial.eval (a:ℂ) _ = Polynomial.eval (a:ℂ) 0
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_zero,h]
  have hi := congrArg (fun p : Polynomial ℂ => p.coeff i.val) he
  simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero,Fin.val_inj,sum_ite_eq,mem_univ,↓reduceIte] using hi

theorem common_ne (hj : 1 ≤ j) (a b : ℕ) :
    Printed.factor j * ((Printed.out j).descFactorial (j-1) : ℂ) *
      ((a:ℂ)*b+1)^(3*j) ≠ 0 := by
  have hd : 0 < (Printed.out j).descFactorial (j-1) :=
    Nat.descFactorial_pos.mpr (by unfold Printed.out; omega)
  have he : (a:ℂ)*b+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a*b)
  exact mul_ne_zero (mul_ne_zero (Printed.factor_ne hj) (by exact_mod_cast hd.ne'))
    (pow_ne_zero _ he)

/-- Linear independence already holds upon testing between coherent
vectors, using the common factor in the printed polynomial. -/
theorem coherent_independent (hj : 1 ≤ j) (c : Printed.Index j → ℂ)
    (h : ∀ z u : ℂ, (∑ s, c s * TwoMode.pair (Printed.out j)
        (Printed.act j s (Printed.coherent (4*j) z 1))
        (Printed.coherent (Printed.out j) u 1)) = 0) :
    ∀ s, c s = 0 := by
  have hh (a b : ℕ) :
      (∑ p : Fin j, (∑ u : Fin (j+1), c (p,u) * (b:ℂ)^u.val) * (a:ℂ)^p.val) = 0 := by
    apply mul_left_cancel₀ (common_ne hj a b)
    rw [mul_zero,← h b a,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,Finset.sum_mul,Printed.coherent_entry hj,map_natCast,map_one,
      one_pow,mul_one]
    refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
    ring
  rintro ⟨p,u⟩
  refine extract (fun t => c (p,t)) ?_ u
  intro b
  exact extract (fun r => ∑ t : Fin (j+1), c (r,t) * (b:ℂ)^t.val) (fun a => hh a b) p

end ParticleLoss.SpinLink
