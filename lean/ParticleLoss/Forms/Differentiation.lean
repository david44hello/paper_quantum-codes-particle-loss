/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Forms.Normalization
public import ParticleLoss.Invariant.Derivative
public import ParticleLoss.Ordered.Boson
import Mathlib.Tactic

/-! # Annihilation is ordinary partial differentiation -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Forms
open Finset Boson Center Invariant
open scoped ComplexConjugate
variable {q N : ℕ} {G : Type} [AddCommGroup G]

theorem parent_factor {B : Occ q N} {Y : Occ q (N-1)} {i : Fin q}
    (h : Y.toMultiset + {i} = B.toMultiset) :
    factor B = factor Y * (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) := by
  have hm : Ordered.multiplicity B.toMultiset =
      Ordered.multiplicity Y.toMultiset * B.toMultiset.count i := by
    rw [← h, add_comm Y.toMultiset, Multiset.singleton_add, Ordered.mult_step, Multiset.count_cons_self]
  rw [factor,factor,hm,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul]

theorem parent_entry (hn : 1 ≤ N) (f : Form q N) (i : Fin q) (Y : Occ q (N-1)) :
    (MvPolynomial.pderiv i (polynomial f)).coeff Y.toMultiset.toFinsupp =
      deriv f i Y / factor Y := by
  let B := Boson.join (Nat.sub_add_cancel hn) Y (Equality.mode i)
  have h : Y.toMultiset + {i} = B.toMultiset := rfl
  have c : (Y.toMultiset.toFinsupp i : ℂ) + 1 = (B.toMultiset.count i : ℂ) := by
    rw [Multiset.toFinsupp_apply, ← h, add_comm Y.toMultiset, Multiset.singleton_add,
      Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
  have sq : (B.toMultiset.count i : ℂ) =
      (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) * (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  rw [MvPolynomial.coeff_pderiv, ← Multiset.toFinsupp_singleton,
    ← Multiset.toFinsupp_add, h, on_degree, c, sq, partial_entry f h, parent_factor h]
  have ne := weight_ne h
  have ny := factor_ne Y
  field_simp

theorem differentiation_proof (hn : 1 ≤ N) (f : Form q N) (i : Fin q) :
    MvPolynomial.pderiv i (polynomial f) = polynomial (deriv f i) := by
  ext m
  by_cases he : m.degree = N-1
  · obtain ⟨Y,rfl⟩ := index_of_degree m he
    rw [parent_entry hn,on_degree]
  · have h : (m + Finsupp.single i 1).degree ≠ N := by
      rw [map_add,Finsupp.degree_single]
      omega
    rw [MvPolynomial.coeff_pderiv,off_degree _ _ h,zero_mul,off_degree _ _ he]

theorem directional_proof (hn : 1 ≤ N) (f : Form q N) (u : Fin q → ℂ) :
    differential (polynomial f) u = polynomial (fun Y => ∑ i, u i * deriv f i Y) := by
  ext m
  unfold differential
  rw [MvPolynomial.coeff_sum]
  simp_rw [differentiation_proof hn, MvPolynomial.coeff_smul,smul_eq_mul]
  by_cases he : m.degree = N-1
  · obtain ⟨Y,rfl⟩ := index_of_degree m he
    simp only [on_degree,mul_div_assoc,Finset.sum_div]
  · simp only [off_degree _ _ he,mul_zero,sum_const_zero]

end ParticleLoss.Forms
