/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Binary.Index
import Mathlib.Tactic

/-! # Every binary split in binomial coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Binary
open Finset Matrix ParticleLoss.TwoMode ParticleLoss.Boson ParticleLoss.Raw
open ParticleLoss.Tensor ParticleLoss.SectorAction
open scoped ComplexConjugate
variable {n m t N K : ℕ}

theorem factorial (B : Occ 2 n) :
    Ordered.multiplicity B.toMultiset * n.choose (index B) = n.factorial := by
  have h : B.toMultiset.count 0 = n - index B := by have := other B; omega
  unfold Ordered.multiplicity
  rw [Fin.prod_univ_two,h]
  change (n-index B).factorial * (index B).factorial * _ = _
  rw [mul_comm, mul_comm (n-index B).factorial, ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial (index_le B)]

theorem cancellation (B : Occ 2 n) : factor B * root n (index B) = 1 := by
  rw [factor,root,mul_assoc,← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Nat.cast_mul,factorial,ParticleLoss.scale,inv_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)).ne'

/-- Every ordered binary string has the raw amplitude of its count. -/
theorem ordered (x : Word) (Y : Tuple 2 n) :
    symmetric (physical n x) (List.ofFn Y) = x (index (occ Y)) := by
  rw [sym_at,physical_entry,← mul_assoc,cancellation,one_mul]

theorem split_factor (Y : Occ 2 m) (Z : Occ 2 t) :
    factor Y * factor Z * Boson.coeff (m+t) t (Y.toMultiset + Z.toMultiset) Z.toMultiset =
      factor (Boson.join rfl Y Z) := by
  have hs := split_scale (N := m+t) (t := t) (Nat.le_add_left t m)
  rw [Nat.add_sub_cancel] at hs
  unfold factor Boson.coeff
  rw [join_eq, split_factorials,hs,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
    Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

/-- The physical split is the weighted Hankel matrix in binary coordinates. -/
theorem split_entry (x : Word) (Y : Occ 2 m) (Z : Occ 2 t) :
    split m t (physical (m+t) x) Y Z =
      root m (index Y) * root t (index Z) * x (index Y + index Z) := by
  let B := Boson.join (n := m+t) rfl Y Z
  have h : Y.toMultiset + Z.toMultiset = B.toMultiset := rfl
  have hb : index B = index Y + index Z := Multiset.count_add _ _ _
  rw [split,of_apply,cut_apply _ _ _ B h]
  apply mul_left_cancel₀ (mul_ne_zero (factor_ne Y) (factor_ne Z))
  rw [mul_comm (physical _ _ B), ← mul_assoc]
  have hf : factor Y * factor Z * Boson.coeff (m+t) t B.toMultiset Z.toMultiset = factor B :=
    split_factor Y Z
  rw [hf,physical_entry,← mul_assoc,cancellation,one_mul,hb,← mul_assoc,
    mul_mul_mul_comm (factor Y),cancellation,cancellation,one_mul,one_mul]

/-- The one-particle split gives the physical weighted slices. -/
theorem one_loss (x : Word) (Y : Occ 2 n) (b : Bool) :
    Boson.splitLoss 2 (n+1) 1 (physical (n+1) x) Y (bit b) =
      physical n (TwoMode.slice b x) Y := by
  change split n 1 (physical (n+1) x) Y (bit b) = _
  rw [split_entry,index_bit,physical_entry]
  have h : root 1 b.toNat = 1 := by cases b <;> norm_num [root]
  rw [h,mul_one]
  rfl

end ParticleLoss.Binary
