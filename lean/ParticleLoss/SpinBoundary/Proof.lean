/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinBoundary.Model
public import ParticleLoss.SpinLink.Statements
import Mathlib.Tactic

/-! # The loss columns have a left inverse -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinBoundary
open ParticleLoss.Binary ParticleLoss.SpinLink
variable {N K : ℕ}

open Matrix ParticleLoss.Boson

theorem count_proof (hn : 1 ≤ N) (W : Fin K → H N) (ho : Orth W) (hs : zeroSpin W) :
    2*K ≤ N ∧ K ≤ N/2 := by
  obtain _ | n := N
  · omega
  let C : Matrix (Occ 2 n) (Bool × Fin K) ℂ :=
    Matrix.of fun Y p => (SpinTrace.loss n (bit p.1) *ᵥ W p.2) Y
  have gram : ((2 : ℂ) • Cᴴ) * C = 1 := by
    rw [Matrix.smul_mul]
    ext ⟨b,k⟩ ⟨d,l⟩
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have e := SpinLink.images W ho hs k l b d
    change (2:ℂ) * (star (SpinTrace.loss n (bit b) *ᵥ W k) ⬝ᵥ
      (SpinTrace.loss n (bit d) *ᵥ W l)) = _
    simp only [e, Prod.mk.injEq]
    split <;> norm_num
  have hr := (Matrix.rank_mul_le_right ((2 : ℂ) • Cᴴ) C).trans C.rank_le_card_height
  rw [gram, Matrix.rank_one, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Boson.sector_card, show 2+n-1 = n+1 by omega, Nat.choose_succ_self_right] at hr
  omega

theorem odd_proof (hn : Odd N) (K : ℕ) : 2*K ≠ N := by
  obtain ⟨j,rfl⟩ := hn
  omega

end ParticleLoss.SpinBoundary
