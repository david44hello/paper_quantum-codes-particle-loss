/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Okada.Coefficient
import Mathlib.Tactic

/-! # Strict dimension loss when m modes are absent -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Okada
open Finset ParticleLoss.Boson ParticleLoss.Compression
open scoped ComplexConjugate
variable {q N K n m : ℕ}

theorem dim_step (hq : 1 ≤ q) (n : ℕ) :
    (dimSym q (n+1):ℝ) = ((q:ℝ)+n) * dimSym q n / (n+1) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast dim_rec hq n

theorem ratio_product (hq : 1 ≤ q) (hk : 1 ≤ K) (n : ℕ) :
    (dimSym K n:ℝ)/dimSym q n =
      ∏ i ∈ range n, ((K:ℝ)+i)/(q+(i:ℝ)) := by
  induction n with
  | zero => simp [dimSym]
  | succ n ih =>
    rw [prod_range_succ, ← ih, dim_step hq,dim_step hk]
    have hd : 0 < (dimSym q n:ℝ) := by exact_mod_cast dim_pos hq n
    field_simp

theorem strict_product (hn : 2 ≤ n) (hm : 0 < m) (hlt : m < q) :
    (dimSym (q-m) n : ℝ) / dimSym q n =
      (∏ i ∈ range n, ((↑(q-m:ℕ):ℝ)+i)/(q+(i:ℝ))) ∧
    (dimSym (q-m) n : ℝ) / dimSym q n < (↑(q-m:ℕ):ℝ)/q := by
  have hq : 1 ≤ q := by omega
  have hk : 1 ≤ q-m := by omega
  have lt : (↑(q-m:ℕ):ℝ) < q := by exact_mod_cast (show q-m < q by omega)
  refine ⟨ratio_product hq hk n,?_⟩
  rw [ratio_product hq hk n]
  let f := fun i : ℕ => ((↑(q-m:ℕ):ℝ)+i)/(q+(i:ℝ))
  have pos (i : ℕ) : 0 < f i := by unfold f; positivity
  have one (i : ℕ) : f i < 1 := (div_lt_one (by positivity : 0 < (q:ℝ)+i)).mpr
    (add_lt_add_left lt _)
  change (∏ i ∈ range n, f i) < _
  have base : f 0 = (↑(q-m:ℕ):ℝ)/q := by simp [f]
  rw [← base]
  induction hn with
  | refl =>
    rw [prod_range_succ,prod_range_one]
    exact mul_lt_of_lt_one_right (pos 0) (one 1)
  | step h ih =>
    rw [prod_range_succ]
    exact lt_trans (mul_lt_of_lt_one_right (prod_pos fun i _ => pos i) (one _)) ih

theorem span_count (hn : 2 ≤ n) (hm : 0 < m) (hlt : m < q)
    (eq : K*q = dimSym q n) : m*K < dimSym q n - dimSym (q-m) n := by
  have rat := (strict_product hn hm hlt).2
  have hd : 0 < (dimSym q n:ℝ) := by exact_mod_cast dim_pos (by omega : 1 ≤ q) n
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (lt_trans hm hlt)
  have le := (div_lt_div_iff₀ hd qpos).mp rat
  rw [← eq, Nat.cast_mul, ← mul_assoc] at le
  have strict := lt_of_mul_lt_mul_right le qpos.le
  have lt : dimSym (q-m) n < (q-m)*K := by exact_mod_cast strict
  have sub : dimSym (q-m) n + m*K < dimSym q n := by
    rw [← eq, mul_comm K q]
    exact (Nat.add_lt_add_right lt _).trans_eq (by rw [← add_mul,Nat.sub_add_cancel hlt.le])
  omega

end ParticleLoss.Okada
