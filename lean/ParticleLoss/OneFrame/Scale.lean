/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneFrame.Base
import Mathlib.Tactic

/-! # Hilbert–Schmidt normalization in all degrees -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneFrame
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.Degree
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem ratio (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (n:ℂ)^2 * (alpha q (n+1) : ℂ) =
      (alpha q n : ℂ) * (value q (n+1) 1 : ℂ) := by
  have hd : (dimSym q (n+1):ℂ) * (n+1) = ((q:ℂ)+n)*dimSym q n := by
    exact_mod_cast dim_rec (by omega : 1 ≤ q) n
  unfold alpha value
  push_cast
  rw [hd]
  ring

theorem recurrence (X : Endo q (n+1)) :
    (n:ℂ)^2 • frame X = raiseBoth q n (frame (contract q n X)) := by
  simp only [frame,Finset.smul_sum,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← duality,map_smul,unit_lift,hs,hs,conjTranspose_smul,star_natCast,Matrix.smul_mul,
    trace_smul,smul_eq_mul,smul_smul,smul_smul]
  congr 1
  ring

/-- Dividing the frame operator by alpha gives the degree-one projection. -/
theorem parseval (hq : 2 ≤ q) (hn : 1 ≤ n) (X : Endo q n) :
    frame X = (alpha q n : ℂ) • part q n 1 X := by
  induction n, hn using Nat.le_induction with
  | base => rw [initial hq,alpha_one hq,Complex.ofReal_one,one_smul]
  | succ n hn ih =>
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← smul_right_inj (pow_ne_zero 2 hn')]
    rw [recurrence,ih,map_smul,lower hn,smul_smul,ratio hq hn,mul_smul,
      smul_inv_smul₀ (value_ne hq hn)]

end ParticleLoss.OneFrame
