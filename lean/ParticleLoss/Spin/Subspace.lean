/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Means
import Mathlib.Tactic

/-! # Polarization and dimension consequences for zero-mean subspaces -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

open ParticleLoss.Polarization
variable {C : Encoder K}

theorem pair_superpose (n : ℕ) (C D : Encoder K) (v : Fin K → ℂ) :
    pair n (superpose C v) (superpose D v) = quad (fun k l => pair n (C k) (D l)) v := by
  unfold pair quad superpose
  simp only [map_sum, map_mul, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intros
  ring

theorem quad_constant (v : Fin K → ℂ) (z : ℂ) :
    quad (fun k l => if k = l then z else 0) v = (∑ k, v k * conj (v k)) * z := by
  simp [quad,mul_ite,Finset.sum_mul]

theorem norm_superpose (orth : Orthonormal N C) (v : Fin K → ℂ) :
    pair N (superpose C v) (superpose C v) = ∑ k, v k * conj (v k) := by
  rw [pair_superpose]
  simp_rw [orth.2]
  rw [quad_constant, mul_one]

theorem marginal_superpose (N : ℕ) (C : Encoder K) (v : Fin K → ℂ) (b d : Bool) :
    OneBody N (superpose C v) b d =
      quad (fun k l => pair (N-1) (slice b (C k)) (slice d (C l))) v :=
  pair_superpose (N-1) (fun k => slice b (C k)) (fun l => slice d (C l)) v

theorem spin_iff_flat (hN : 1 ≤ N) (orth : Orthonormal N C) :
    Anticoherent N C ↔ Flat N C half := by
  rw [spin_iff_uniform hN]
  constructor
  · intro uniform k l b d
    apply polarize (fun i j => pair (N-1) (slice b (C i)) (slice d (C j))) (half b d) _ k l
    intro v hv
    rw [← marginal_superpose, uniform v ((norm_superpose orth v).trans hv)]
  · intro h v hv
    rw [norm_superpose orth] at hv
    funext b d
    rw [marginal_superpose]
    unfold Flat at h
    simp_rw [h]
    rw [quad_constant, hv, one_mul]

theorem spin_gram (hN : 1 ≤ N) (orth : Orthonormal N C) (h : Anticoherent N C)
    (k l : Fin K) (b d : Bool) :
    (N:ℂ) * pair (N-1) (slice d (C l)) (slice b (C k)) =
      if b = d ∧ k = l then (N:ℂ)/2 else 0 := by
  rw [(spin_iff_flat hN orth).mp h l k d b]
  by_cases hk : k = l <;> by_cases hb : b = d <;>
    simp [half,hk,hb,eq_comm,div_eq_mul_inv]

theorem spin_bound (hN : 2 ≤ N) (orth : Orthonormal N C) (h : Anticoherent N C) :
    K ≤ N/2 ∧ (2*K = N → N ≤ 6) := by
  have flat := (spin_iff_flat (by omega) orth).mp h
  have le := flat_bound hN orth flat
  exact ⟨by omega, fun e => perfect_flat_bound hN e orth flat⟩

theorem perfect_spin (hN : 3 ≤ N) (eq : 2*K = N) (h : TwoMode.Corrects N C) :
    Anticoherent N C := by
  obtain ⟨G,g⟩ := recovery_flat (by omega) h
  have ge : G = half := funext fun b => funext (balance hN eq h.1 g b)
  exact (spin_iff_flat (by omega) h.1).mpr (ge ▸ g)

end ParticleLoss.Spin
