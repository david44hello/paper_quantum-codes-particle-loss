/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Sector
import Mathlib.Tactic

/-! # Trace correction under particle-hole duality -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Sector q N → ℂ} {G : Sector q 1 → Sector q 1 → ℂ}

theorem dual_common (hN : 1 ≤ N) (hq : N < q) (ho : Orth W)
    (h : Common (splitLoss q N 1 true) W G) :
    Common (splitLoss q (q-N) 1 true) (dual W) (dualGram q N G) := by
  intro k l T S
  obtain ⟨i,rfl⟩ := point_surj T
  obtain ⟨j,rfl⟩ := point_surj S
  have holes_pos : 1 ≤ q-N := by omega
  have ne : (↑(q-N:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show q-N ≠ 0 by omega)
  apply mul_left_cancel₀ ne
  rw [← particle_pair holes_pos,extend_dual hq.le,extend_dual hq.le,hole_pair,
    particle_pair hN,extend_pair,ho k l,h k l]
  by_cases eq : k = l
  · subst l
    simp only [dualGram,point_inj,↓reduceIte,mul_div_cancel₀ _ ne]
  · simp [eq]

theorem dual_corrects (hN : 1 ≤ N) (hq : N < q) (hk : 0 < K)
    (h : Corrects (splitLoss q N 1 true) W) :
    Corrects (splitLoss q (q-N) 1 true) (dual W) := by
  obtain ⟨G,hg⟩ := Bound.recovery_common h
  exact RecoveryCriterion.common_corrects hk (SquareFree.normalized_split (by omega) true)
    (dual_orth hq.le h.1) (dual_common hN hq h.1 hg)

theorem dual_bound (hN : 1 ≤ N) (hq : 2 ≤ q-N)
    (h : Corrects (splitLoss q N 1 true) W) : K*q ≤ q.choose (N+1) := by
  by_cases hk : K = 0
  · simp [hk]
  have dual_h := dual_corrects hN (by omega) (Nat.pos_of_ne_zero hk) h
  have le := SquareFree.square_free_bound (show q-N ≤ q by omega) le_rfl
    (show 2*1 ≤ q-N by omega) true dual_h
  rwa [Nat.choose_one_right, Nat.sub_sub, Nat.choose_symm (by omega : N+1 ≤ q)] at le

theorem strict_iff (hN : 1 ≤ N) (hq : N ≤ q) :
    q.choose (N+1) < q.choose (N-1) ↔ q < 2*N := by
  have a := Nat.choose_succ_right_eq q N
  have b := Nat.choose_succ_right_eq q (N-1)
  rw [Nat.sub_add_cancel hN,show q-(N-1)=q-N+1 by omega] at b
  have pos := Nat.choose_pos hq
  have x : q.choose (N+1) * ((N+1)*(q-N+1)) = q.choose N * ((q-N)*(q-N+1)) := by
    rw [← mul_assoc,a,mul_assoc]
  have y : q.choose (N-1) * ((N+1)*(q-N+1)) = q.choose N * (N*(N+1)) := by
    rw [mul_comm (N+1),← mul_assoc,← b,mul_assoc]
  rw [← Nat.mul_lt_mul_right (show 0 < (N+1)*(q-N+1) by positivity),x,y,
    Nat.mul_lt_mul_left pos]
  constructor
  · intro h
    by_contra! hn
    have le : N ≤ q-N := by omega
    exact (not_lt_of_ge (Nat.mul_le_mul le (Nat.succ_le_succ le))) h
  · intro h
    have lt : q-N < N := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt lt (Nat.succ_lt_succ lt)

end ParticleLoss.Holes
