/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HaarBound.Jensen
import Mathlib.Tactic

/-! # The two full-group averaging bounds -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HaarBound
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Input
open ParticleLoss.Haar
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q N t K : ℕ} {A E I J : Type}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

/-- The symmetric-power converse by Haar averaging. -/
theorem boson (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hq : 1 ≤ q) (hh : 2*t ≤ N) {W : Fin K → Boson.Occ q N → ℂ}
    (h : Corrects (Boson.splitLoss q N t) W) (hp : 0 < K) :
    Real.log K ≤ Real.log ((q+(N-t)-1).choose (N-t)) - Real.log ((q+t-1).choose t) := by
  have hl := boson_linear q N t
  have ht : t ≤ N := by omega
  have hn := Boson.normalized_split (q := q) ht
  have hf := Boson.further_split hq hh
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨hm,_,_,hi⟩ := Input.code hl hn hf h.1 hc hp
  obtain ⟨ha,he,_⟩ := mixed hl hn hf _ hm
  have hs : Triple (Boson.splitLoss q N t) (fun X : Modes q => sym X N)
      (fun X => sym X (N-t)) (fun X => sym X t) :=
    ⟨(actions q N).1, (actions q (N-t)).1, (actions q t).1,
      fun X => SectorAction.boson (X := X.val) X.property.1 ht⟩
  have hle := HaarBound.bound μ hl hn hf hs _ hm (Haar.boson μ hq _ ha) (Haar.boson μ hq _ he)
  rw [hi,Boson.sector_card,Boson.sector_card] at hle
  exact hle

/-- The exterior-power converse by Haar averaging. -/
theorem fermion (μ : Measure (UG q)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hq : N ≤ q) (hh : 2*t ≤ N) {W : Fin K → Nested.Sector q N → ℂ}
    (h : Corrects (Nested.splitLoss q N t true) W) (hp : 0 < K) :
    Real.log K ≤ Real.log (q.choose (N-t)) - Real.log (q.choose t) := by
  have hl := square_free_linear q N t true
  have ht : t ≤ N := by omega
  have hn := SquareFree.normalized_split (q := q) ht true
  have hf := SquareFree.further_split (q := q) hh true
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨hm,_,_,hi⟩ := Input.code hl hn hf h.1 hc hp
  obtain ⟨ha,he,_⟩ := mixed hl hn hf _ hm
  have hs : Triple (Nested.splitLoss q N t true) (fun X : Modes q => extPower X N)
      (fun X => extPower X (N-t)) (fun X => extPower X t) :=
    ⟨(actions q N).2, (actions q (N-t)).2, (actions q t).2,
      fun X => SectorAction.fermion (X := X.val) X.property.1 ht⟩
  have hle := HaarBound.bound μ hl hn hf hs _ hm
    (Haar.fermion μ (by omega : N-t ≤ q) _ ha) (Haar.fermion μ (ht.trans hq) _ he)
  rw [hi,Nested.sector_card,Nested.sector_card] at hle
  exact hle

end ParticleLoss.HaarBound
