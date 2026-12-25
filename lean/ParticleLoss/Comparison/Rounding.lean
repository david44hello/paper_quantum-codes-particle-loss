/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Comparison.Model
public import ParticleLoss.Nested.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Comparison
open Finset Nested Progression Rates
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

theorem outside_proof : modulus 4 = 12 ∧ ¬ Nat.ModEq (modulus 4) 8 4 := by
  decide +kernel

theorem half_distance_proof (D : Design q N t K) {B C : Sector q N}
    (hB : B ∈ blocks D) (hC : C ∈ blocks D) (h : B ≠ C) :
    t+1 ≤ ((B.val \ C.val).card + (C.val \ B.val).card) / 2 := by
  have hb := (separation D hB hC h).2
  have hc := (separation D hC hB h.symm).2
  omega

theorem same_ceiling {a b c k : ℕ} (hb : 0 < b) (hc : 0 < c) (he : a*c = k*b) :
    a ⌈/⌉ b = k ⌈/⌉ c := by
  have h (x : ℕ) : a ⌈/⌉ b ≤ x ↔ k ⌈/⌉ c ≤ x := by
    rw [ceilDiv_le_iff_le_mul hb, ceilDiv_le_iff_le_mul hc]
    constructor
    · intro hx
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [← he]
      exact (Nat.mul_le_mul_right c hx).trans_eq (by ring)
    · intro hx
      apply Nat.le_of_mul_le_mul_right _ hc
      rw [he]
      exact (Nat.mul_le_mul_right b hx).trans_eq (by ring)
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem ceiling_proof (D : Design q N t K) :
    (blocks D).card * N.choose t = K * q.choose t ∧
    rounded D = K ⌈/⌉ N.choose t ∧
    K ≤ N.choose t * rounded D ∧ N.choose t * rounded D < K + N.choose t ∧
    rounded D ≤ K := by
  obtain ⟨hk,hq,he⟩ := dimension D
  have hc := Nat.choose_pos (show t ≤ N by have := D.half; omega)
  have hm := (total_count D).trans he.symm
  have hr : rounded D = K ⌈/⌉ N.choose t := same_ceiling hq hc hm
  refine ⟨hm,hr,?_,?_,?_⟩
  · rw [hr]
    exact (ceilDiv_le_iff_le_mul hc).mp le_rfl
  · rw [hr, Nat.ceilDiv_eq_add_pred_div, mul_comm]
    apply lt_of_le_of_lt (Nat.div_mul_le_self _ _)
    omega
  · rw [hr, ceilDiv_le_iff_le_mul hc]
    exact Nat.le_mul_of_pos_left _ hc

theorem nine_proof (D : Design 9 3 1 4) : rounded D = 2 ∧ rounded D < 4 := by
  rw [(ceiling_proof D).2.1]
  decide +kernel

end ParticleLoss.Comparison
