/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinProjector.Centered
import Mathlib.Tactic

/-! # The normalized symmetric state and all its lower marginals -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinProjector
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n N K M r : ℕ}

theorem dot_pair (N : ℕ) (x y : TwoMode.Word) :
    star (physical N x) ⬝ᵥ physical N y = TwoMode.pair N y x := by
  rw [← pairing,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem scaled_op (N : ℕ) (A : ℕ → TwoMode.Word) (a : ℂ) :
    SpinTrace.operator N (fun i j => a * A i j) = a • SpinTrace.operator N A := by
  ext Y Z
  rw [SpinTrace.operator,of_apply,Matrix.smul_apply,smul_eq_mul,SpinTrace.operator,of_apply,
    mul_left_comm]

/-- A normalized vector in twice the degree, with the exact first
marginal and every lower symmetric marginal uniform. -/
theorem normalized (W : Fin K → H (n+1)) (hn : 3 ≤ n+1) (eq : 2*K = n+1)
    (h : Corrects (Boson.splitLoss 2 (n+1) 1) W) :
    ∃ (v : H ((n+1)+(n+1))) (a : ℝ), 0 < a ∧ star v ⬝ᵥ v = 1 ∧
      topMap (n+1) v = (a:ℂ) • centered W ∧
      (a:ℂ)^2 * trace (centered W * (centered W)ᴴ) = 1 ∧
      marginal (n+1) v =
        (trace (centered W * (centered W)ᴴ))⁻¹ • (centered W * (centered W)ᴴ) ∧
      ∀ r ≤ n, marginal r v = ((r:ℂ)+1)⁻¹ • (1 : Op r) := by
  let C := fun k => DecoderChange.rawWord (W k)
  have hc : TwoMode.Corrects (n+1) C := (DecoderChange.physical_corrects W).mp h
  obtain ⟨G,hg⟩ := TwoMode.recovery_flat (by omega) hc
  have he : centered W = SpinTrace.operator (n+1) (TwoMode.centered (n+1) C) := by
    simpa only [C,encoder_eq] using (operators (n+1) C).2
  obtain ⟨x,a,ha,hx,hs,ht,hfirst,hl⟩ := Symmetric.symmetric_vector hn eq hc.1 hg
  rw [two_mul] at hx hfirst hl
  refine ⟨physical ((n+1)+(n+1)) x,a,ha,(dot_pair _ x x).trans hx.2,?_,?_,?_,?_⟩
  · rw [he,← scaled_op]
    exact ((signed_iff _ _).mp hs).symm
  · rw [he,gram_trace]
    exact ht
  · rw [he,gram_trace,marginals (by omega)]
    ext Y Z
    rw [SpinTrace.operator,of_apply,hfirst _ (index_le Y) _ (index_le Z),
      Matrix.smul_apply,smul_eq_mul,gram,div_eq_mul_inv]
    ring
  · intro r hr
    rw [marginals (by omega)]
    exact op_scalar _ _ (hl r hr)

end ParticleLoss.SpinProjector
