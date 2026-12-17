/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Completion
import Mathlib.Tactic

/-! # Recovery from orthogonal half-norm images without saturation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

variable {C : Encoder K}

def complete (n : ℕ) (C : Encoder K) (j : Fin K) : TwoMode.Recovery K (2+(n+2)) :=
  fun a => Sum.elim (decoder n C) (extra (n+1) C j) (finSumFinEquiv.symm a)

theorem complete_tp (h : Flat (n+2) C half) (r : Fin K)
    (i j : ℕ) (hi : i < n+2) (hj : j < n+2) :
    (∑ a, ∑ k, complete n C r a k i * conj (complete n C r a k j)) =
      if i = j then weight (n+1) i else 0 := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n+2)), Fintype.sum_sum_type]
  simp only [complete, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [main_pair, extra_pair (n := n+1) h r i j (by omega) (by omega), ← mul_add,
    rest, add_sub_cancel]
  by_cases eq : i = j
  · subst j
    simp only [delta,↓reduceIte,mul_assoc,mul_inv_cancel₀ (weight_ne (show i ≤ n+1 by omega)),mul_one]
  · simp [delta,eq,Ne.symm eq]

theorem complete_output (h : Flat (n+2) C half) (r : Fin K) (k l x y : Fin K) :
    (∑ a, ∑ b, amplitude (n+2) C (complete n C r) a b x k *
      conj (amplitude (n+2) C (complete n C r) a b y l)) =
      if x = k ∧ y = l then 1 else 0 := by
  have left (a : Fin 2) (b : Bool) (x k : Fin K) :
      amplitude (n+2) C (complete n C r) (finSumFinEquiv (.inl a)) b x k =
        amplitude (n+2) C (decoder n C) a b x k := by
    simp only [amplitude,complete,Equiv.symm_apply_apply,Sum.elim_inl]
  have right (a : Fin (n+2)) (b : Bool) (x k : Fin K) :
      amplitude (n+2) C (complete n C r) (finSumFinEquiv (.inr a)) b x k = 0 := by
    simpa only [amplitude,complete,Equiv.symm_apply_apply,Sum.elim_inr] using
      extra_vanish (n := n+1) h r a b x k
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n+2)), Fintype.sum_sum_type]
  simp only [left,right,zero_mul,sum_const_zero,add_zero,main_output h]

theorem half_recovery (hN : 2 ≤ N) (hk : 0 < K) (h : Flat N C half)
    (supp : ∀ k i, N < i → C k i = 0) : TwoMode.Corrects N C := by
  obtain _|_|n := N
  · omega
  · omega
  let r : Fin K := ⟨0,hk⟩
  refine ⟨⟨supp,?_⟩,2+(n+2),complete n C r,?_,complete_output h r⟩
  · intro k l
    rw [pair_split]
    have a := h k l false false
    have b := h k l true true
    simp only [show n+2-1 = n+1 by omega] at a b
    rw [a,b]
    split <;> norm_num [half]
  · exact fun i hi j hj => complete_tp h r i j hi hj

end ParticleLoss.Spin
