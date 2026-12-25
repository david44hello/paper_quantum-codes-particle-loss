/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Growth.Cover
public import ParticleLoss.Separated.Statements
public import ParticleLoss.Rates.Statements
import Mathlib.Tactic

/-! # Polynomial growth for every fixed loss count below half -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Growth
open Finset Nested Rates
variable {q N t : ℕ}
/-- The same positive dimension can be realized in all three models. -/
theorem simultaneous_proof (hq : N ≤ q) (ht : t ≤ N) :
    ∃ K : ℕ, 0 < K ∧ q.choose (N-t) ≤ (N.choose t)^2 * K * q.choose t ∧
      ∀ kind : Kind, realizable q N t kind K := by
  obtain ⟨F,hs,hc⟩ := covering_proof q N t
  have lower := count_proof hq ht hc
  have hp := (Nat.choose_pos ((Nat.sub_le N t).trans hq)).trans_le lower
  have hf := card_pos.mp (Nat.pos_of_mul_pos_right hp)
  obtain ⟨hk,μ,_,_,hw⟩ := Separated.guarantee ht hf hs
  let K := F.card ⌈/⌉ q.choose t
  have he : F.card ≤ q.choose t * K :=
    (ceilDiv_le_iff_le_mul (Nat.choose_pos (ht.trans hq))).mp (le_refl K)
  refine ⟨K,hk,lower.trans ((Nat.mul_le_mul_right _ he).trans_eq (by ring)),?_⟩
  intro kind
  cases kind with
  | fermion => exact ⟨_,hw true⟩
  | hardCore => exact ⟨_,hw false⟩
  | boson => exact ⟨_,Padding.hard_core_boson ht hk (hw false)⟩

theorem bounds_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N) (kind : Kind) :
    ∃ K : ℕ, optimum q N t kind K ∧ 0 < K ∧
      q.choose (N-t) ≤ (N.choose t)^2 * K * q.choose t ∧
      K * dim q t kind ≤ dim q (N-t) kind := by
  classical
  obtain ⟨L,hL,hlo,hw⟩ := simultaneous_proof hq (show t ≤ N by omega)
  have he : 0 < dim q t kind := by
    cases kind <;> apply Nat.choose_pos <;> omega
  have hb (J : ℕ) (hJ : realizable q N t kind J) : J ≤ dim q (N-t) kind :=
    (Nat.le_mul_of_pos_right J he).trans (Rates.bound ht hh hq kind hJ)
  let f := realizable q N t kind
  let K := Nat.findGreatest f (dim q (N-t) kind)
  have hK : f K := Nat.findGreatest_spec (hb L (hw kind)) (hw kind)
  have htop (J : ℕ) (hJ : f J) : J ≤ K := Nat.le_findGreatest (hb J hJ) hJ
  have hk := htop L (hw kind)
  exact ⟨K,⟨hK,htop⟩,hL.trans_le hk,
    hlo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)),Rates.bound ht hh hq kind hK⟩

theorem powers_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N) (kind : Kind) :
    ∃ K : ℕ, optimum q N t kind K ∧ 0 < K ∧
      t.factorial * (q+t-N)^(N-2*t) ≤ (N-t).factorial * (N.choose t)^2 * K ∧
      (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  obtain ⟨K,hK,hp,hlo,hhi⟩ := bounds_proof hq ht hh kind
  refine ⟨K,hK,hp,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ q))
    calc
      _ ≤ t.factorial * (q-t).descFactorial (N-2*t) * q.choose t := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_sub_le_descFactorial (q-t) (N-2*t))
      _ = _ := falling_ratio q hh
      _ ≤ _ := (Nat.mul_le_mul_left (N-t).factorial hlo).trans_eq (by ring)
  · cases kind with
    | fermion => exact upper_free hq hh hhi
    | hardCore => exact upper_free hq hh hhi
    | boson => exact upper_boson ht hq hh hhi

/-- The threshold works simultaneously for the three sector choices. -/
theorem unbounded_proof (ht : 1 ≤ t) (hh : 2*t < N) (L : ℕ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ kind : Kind, ∃ K, optimum q N t kind K ∧ L ≤ K := by
  let c := (N-t).factorial * (N.choose t)^2
  have hc : 0 < c := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.choose_pos (by omega)) _)
  refine ⟨N+c*L,?_⟩
  intro q hq kind
  obtain ⟨K,hK,_,lo,_⟩ := powers_proof (by omega : N ≤ q) ht hh kind
  refine ⟨K,hK,Nat.le_of_mul_le_mul_left ?_ hc⟩
  calc
    c * L ≤ q+t-N := by omega
    _ ≤ (q+t-N)^(N-2*t) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)
    _ ≤ c * K := lo

end ParticleLoss.Growth
