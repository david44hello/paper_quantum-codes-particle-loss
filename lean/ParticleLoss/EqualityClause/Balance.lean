/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EqualityClause.Bound
import Mathlib.Tactic

/-! # The equality clause and the physical common state -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EqualityClause
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution ParticleLoss.Detection
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

/-- At the strictly larger first branch, the degree-one distribution vanishes. -/
theorem vanishes (hq : 2 ≤ q) (hn : 3 ≤ n) (h : Corrects (splitLoss q n 1) W)
    (eq : (K:ℝ) = Okada.first q n) : residual W = 0 ∧ A W 1 = 0 := by
  have hk : 0 < K := by exact_mod_cast ((first_pos hq (by omega : 2 ≤ n)).trans_eq eq.symm)
  have hr : residual W = 0 := by
    rw [identity hq (by omega) hk h,eq,Okada.first]
    have hd := sub_pos.mpr (decreasing hq (by omega : 1 ≤ n) (by omega : 0 < n) le_rfl)
    rw [mul_div_cancel₀ _ hd.ne',sub_self]
  refine ⟨hr,residual_zero hq hn (A W) (fun i hi => Distribution.nonnegative hq hi W) ?_⟩
  rwa [← eq]

/-- The sharp dimension equality forces traceless orthogonality and then balance. -/
theorem balance (hq : 2 ≤ q) (hn : 3 ≤ n) (h : Corrects (splitLoss q n 1) W)
    (eq : K*q = dimSym q (n-1)) :
    A W 1 = 0 ∧ TracelessOrthogonal W ∧
    Common (splitLoss q n 1) W (fun i k => if i = k then (q:ℂ)⁻¹ else 0) := by
  have hk : 0 < K := Nat.pos_of_mul_pos_right (eq.symm ▸ dim_pos (by omega : 1 ≤ q) (n-1))
  have ht : (K:ℝ) = Okada.first q n := by
    rw [(branches hq (by omega : 2 ≤ n)).2.2,eq_div_iff (by positivity : (q:ℝ) ≠ 0)]
    exact_mod_cast eq
  have ha := (vanishes hq hn h ht).2
  have ho := (Detection.orthogonal_iff hq (by omega) hk W).mp ha
  exact ⟨ha,ho,uniform_of_traceless (by omega) (by omega) h.1 (Bound.recovery_common h) ho⟩

end ParticleLoss.EqualityClause
