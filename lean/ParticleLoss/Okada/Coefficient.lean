/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Okada.Model
import Mathlib.Tactic

/-! # Monotonicity and the two candidate values -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Okada
open Finset ParticleLoss.Boson ParticleLoss.Compression
open scoped ComplexConjugate
variable {q N K n m : ℕ}

theorem dim_pos (hq : 1 ≤ q) (n : ℕ) : 0 < dimSym q n :=
  Nat.choose_pos (by omega)

theorem decreasing (hq : 2 ≤ q) (hN : 1 ≤ N) {i j : ℕ} (lt : i < j) (_hj : j ≤ N) :
    W₁ q N j < W₁ q N i := by
  have hd : 0 < (dimSym q N:ℝ) := by exact_mod_cast dim_pos (by omega : 1 ≤ q) N
  have diff : ((j:ℝ)-i) * ((j:ℝ)+i+q-1) > 0 := by
    apply mul_pos
    · exact sub_pos.mpr (by exact_mod_cast lt)
    · exact sub_pos.mpr (by exact_mod_cast (show 1 < j+i+q by omega))
  unfold W₁
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_right
  rw [mul_assoc, mul_assoc (q:ℝ) ((N:ℝ)-i)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith only [diff]

theorem minimum (hq : 2 ≤ q) (hN : 1 ≤ N) :
    W₁ q N N = -(((q:ℝ)+1)*N) / ((dimSym q N:ℝ)*(N+(q:ℝ))) ∧
    ∀ j ≤ N, W₁ q N N ≤ W₁ q N j := by
  constructor
  · have hd : 0 < (dimSym q N:ℝ) := by exact_mod_cast dim_pos (by omega : 1 ≤ q) N
    unfold W₁
    field_simp
    ring
  · intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (decreasing hq hN lt le_rfl).le

theorem dim_rec (hq : 1 ≤ q) (n : ℕ) :
    dimSym q (n+1) * (n+1) = (q+n) * dimSym q n := by
  unfold dimSym
  rw [show q+(n+1)-1 = q+n by omega]
  have h := Nat.add_one_mul_choose_eq (q+n-1) n
  rw [Nat.sub_add_cancel (show 1 ≤ q+n by omega)] at h
  exact h.symm

theorem branches (hq : 2 ≤ q) (hN : 2 ≤ N) :
    first q N = ((dimSym q N:ℝ)*N) / (q*(N+(q:ℝ)-1)) ∧
    second q N = ((dimSym q N:ℝ)*N) / (q*((q:ℝ)+1)*(N-1:ℝ)) ∧
    first q N = (dimSym q (N-1):ℝ)/q := by
  have hd : 0 < (dimSym q N:ℝ) := by exact_mod_cast dim_pos (by omega : 1 ≤ q) N
  have hq' : 0 < (q:ℝ) := by positivity
  have h1 : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have h2 : 0 < (N:ℝ)+q-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N+q by omega))
  have h0 := sub_pos.mpr (decreasing hq (by omega : 1 ≤ N) (by omega : 0 < N) le_rfl)
  have hN1 := sub_pos.mpr (decreasing hq (by omega : 1 ≤ N) (by omega : 1 < N) le_rfl)
  have e : first q N = ((dimSym q N:ℝ)*N) / (q*(N+(q:ℝ)-1)) := by
    rw [first, div_eq_div_iff h0.ne' (by positivity)]
    unfold W₁
    push_cast
    field_simp
    ring
  refine ⟨e,?_,?_⟩
  · rw [second,div_eq_div_iff hN1.ne' (by positivity)]
    unfold W₁
    push_cast
    field_simp
    ring
  · have d := dim_rec (by omega : 1 ≤ q) (N-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), show q+(N-1) = N+q-1 by omega] at d
    have dc := congrArg (fun x : ℕ => (x:ℝ)) d
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N+q),Nat.cast_add,Nat.cast_one] at dc
    rw [e,dc]
    field_simp

theorem active (hq : 2 ≤ q) (hN : 3 ≤ N) :
    second q N < first q N ∧ max (first q N) (second q N) = (dimSym q (N-1):ℝ)/q := by
  obtain ⟨a,b,c⟩ := branches hq (by omega : 2 ≤ N)
  have hd : 0 < (dimSym q N:ℝ) := by exact_mod_cast dim_pos (by omega : 1 ≤ q) N
  have lt : second q N < first q N := by
    rw [a,b]
    have h2 : 0 < (N:ℝ)+q-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N+q by omega))
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    rw [mul_assoc (q:ℝ)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have e : 0 < (q:ℝ) * (N-2:ℝ) := mul_pos (by positivity)
      (sub_pos.mpr (by exact_mod_cast (show 2 < N by omega)))
    linarith
  exact ⟨lt,(max_eq_left lt.le).trans c⟩

theorem residual_zero (hq : 2 ≤ q) (hN : 3 ≤ N) (A : ℕ → ℝ)
    (pos : ∀ j ≤ N, 0 ≤ A j)
    (eq : (W₁ q N 1 - W₁ q N N - (first q N)⁻¹) * A 1 +
      (∑ j ∈ Icc 2 N, (W₁ q N j - W₁ q N N) * A j) = 0) :
    A 1 = 0 := by
  have d := sub_pos.mpr (decreasing hq (by omega : 1 ≤ N) (by omega : 1 < N) le_rfl)
  have lt := (active hq hN).1
  rw [second,one_div] at lt
  have inv := (one_div_lt_one_div_of_lt (inv_pos.mpr d) lt)
  rw [one_div,one_div,inv_inv] at inv
  have tail : 0 ≤ ∑ j ∈ Icc 2 N, (W₁ q N j - W₁ q N N) * A j :=
    sum_nonneg fun j hj => mul_nonneg
      (sub_nonneg.mpr ((minimum hq (by omega : 1 ≤ N)).2 j (mem_Icc.mp hj).2))
      (pos j (mem_Icc.mp hj).2)
  apply le_antisymm _ (pos 1 (by omega))
  by_contra! bad
  have := mul_pos (sub_pos.mpr inv) bad
  linarith only [eq,tail,this]

end ParticleLoss.Okada
