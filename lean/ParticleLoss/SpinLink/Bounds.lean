/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinLink.Means
import Mathlib.Tactic

/-! # Physical one-loss codes and the sharp equality cases -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinLink
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open ParticleLoss.SpinProjector ParticleLoss.DecoderChange
open scoped ComplexConjugate
variable {n N K j : ℕ}

theorem loss_image (b : Bool) (x : H (n+1)) :
    SpinTrace.loss n (bit b) *ᵥ x = physical n (TwoMode.slice b (rawWord x)) := by
  funext Y
  have he := SpinTrace.slice_vector b (rawWord x) Y
  rw [(DecoderChange.word _).2] at he
  exact he

/-- Polarization gives two orthogonal loss images per logical vector. -/
theorem images (W : Fin K → H (n+1)) (h : Orth W) (hs : zeroSpin W)
    (k l : Fin K) (b d : Bool) :
    (star (SpinTrace.loss n (bit b) *ᵥ W k) ⬝ᵥ (SpinTrace.loss n (bit d) *ᵥ W l)) =
      if b = d ∧ k = l then (1/2:ℂ) else 0 := by
  have hf := (Spin.spin_iff_flat (Nat.succ_pos n) (raw_orth W h)).mp ((anticoherent W).mp hs)
  rw [loss_image,loss_image,dot_pair]
  have hg := hf l k d b
  change TwoMode.pair n _ _ = _ at hg
  rw [hg]
  by_cases e : k = l <;> by_cases f : b = d <;> simp [TwoMode.half,e,f,eq_comm]

/-- The zero-mean dimension bound and equality obstruction. -/
theorem bound (hN : 2 ≤ N) (W : Fin K → H N) (h : Orth W) (hs : zeroSpin W) :
    K ≤ N/2 ∧ (2*K = N → N ≤ 6) := by
  exact Spin.spin_bound hN (raw_orth W h) ((anticoherent W).mp hs)

/-- A perfect one-loss code has zero mean spin throughout its image. -/
theorem perfect_mean (hn : 3 ≤ n+1) (eq : 2*K = n+1) (W : Fin K → H (n+1))
    (h : Corrects (Boson.splitLoss 2 (n+1) 1) W) : zeroSpin W := by
  rw [anticoherent]
  exact Spin.perfect_spin hn eq ((physical_corrects W).mp h)

/-- Exact equality in the original physical recovery model. -/
theorem attainment (hN : 2 ≤ N) :
    (∃ K, 2*K = N ∧ ∃ W : Fin K → H N, Corrects (Boson.splitLoss 2 N 1) W) ↔
    N = 2 ∨ N = 4 ∨ N = 6 := by
  rw [← TwoMode.perfect_iff hN]
  obtain _|n := N
  · omega
  constructor
  · rintro ⟨K,hk,W,hw⟩
    exact ⟨K,hk,_,(physical_corrects W).mp hw⟩
  · rintro ⟨K,hk,C,hc⟩
    exact ⟨K,hk,_,(DecoderChange.corrects (n := n) C hc.1.1).mpr hc⟩

end ParticleLoss.SpinLink
