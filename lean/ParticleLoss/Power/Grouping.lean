/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Power.Restriction
import Mathlib.Tactic

/-! # Intertwining on the two occupation factors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Power
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open scoped ComplexConjugate ComplexOrder
variable {q n m t : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {X : Matrix (Fin q) (Fin q) ℂ}

def block (v : Tuple q (m+t) → ℂ) : Matrix (Tuple q m) (Tuple q t) ℂ :=
  Matrix.of fun Y Z => v (Fin.append Y Z)

theorem embedded_block (V : Split I A E) (T : Expansion q I) (L : Expansion q A) (R : Expansion q E)
    (hg : Groups T L R (m+t) m t V) (hc : Coords T (m+t)) (hl : Coords L m) (hr : Coords R t)
    (v : I → ℂ) :
    block (embed T (m+t) *ᵥ v) = embed L m * Matrix.of (V v) * (embed R t)ᵀ := by
  ext Y Z
  rw [block,of_apply,embedded _ hc,List.ofFn_fin_append, hg.2, Matrix.mul_assoc,
    Matrix.mul_apply, grouped, hl _ Y]
  apply sum_congr rfl
  intro a _
  rw [hr _ Z, Matrix.mul_apply]
  simp only [embed, of_apply, transpose_apply, mul_comm]

theorem trim (L : Expansion q A) (R : Expansion q E)
    (ha : Raw.Isometry L m) (he : Raw.Isometry R t) (B : Matrix A E ℂ) :
    (embed L m)ᴴ * (embed L m * B * (embed R t)ᵀ) * ((embed R t)ᴴ)ᵀ = B := by
  rw [← Matrix.mul_assoc (embed L m)ᴴ, ← Matrix.mul_assoc (embed L m)ᴴ, isometric L ha,
    Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, isometric R he, transpose_one, Matrix.mul_one]

/-- Restriction of a tensor power intertwines the occupation split whenever
it preserves the three sectors. -/
theorem respects (V : Split I A E) (T : Expansion q I) (L : Expansion q A) (R : Expansion q E)
    (hg : Groups T L R n m t V) (hc : Coords T n) (hl : Coords L m) (hr : Coords R t)
    (hi : Raw.Isometry T n) (ha : Raw.Isometry L m) (he : Raw.Isometry R t)
    (hx : Xᴴ * X = 1) (hT : Stable T n X) (hL : Stable L m X) (hR : Stable R t X) :
    Respects V (sector T n X) (sector L m X) (sector R t X) := by
  obtain rfl := hg.1
  have hU := restriction T hc hi hT
  have hP := restriction L hl ha hL
  have hQ := restriction R hr he hR
  refine ⟨(sector_laws T hi hU hx X).1, (sector_laws L ha hP hx X).1,
    (sector_laws R he hQ hx X).1, ?_⟩
  intro v
  have hu : embed T (m+t) *ᵥ sector T (m+t) X *ᵥ v =
      tensor X (m+t) *ᵥ embed T (m+t) *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, show embed T (m+t) * sector T (m+t) X =
      tensor X (m+t) * embed T (m+t) from hU]
  have h := congrArg (block (m := m) (t := t)) hu
  have hf : block (m := m) (t := t) (tensor X (m+t) *ᵥ embed T (m+t) *ᵥ v) =
      tensor X m * block (m := m) (t := t) (embed T (m+t) *ᵥ v) * (tensor X t)ᵀ :=
    grouped_action X _
  rw [hf, embedded_block V T L R hg hc hl hr, embedded_block V T L R hg hc hl hr] at h
  unfold Realizes at hP hQ
  have hmiddle : tensor X m * (embed L m * Matrix.of (V v) * (embed R t)ᵀ) * (tensor X t)ᵀ =
      embed L m * (sector L m X * Matrix.of (V v) * (sector R t X)ᵀ) * (embed R t)ᵀ := by
    rw [← Matrix.mul_assoc (tensor X m), ← Matrix.mul_assoc (tensor X m), ← hP,
      Matrix.mul_assoc _ (embed R t)ᵀ, ← transpose_mul, ← hQ, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmiddle] at h
  exact (trim L R ha he _).symm.trans ((congrArg
    (fun B => (embed L m)ᴴ * B * ((embed R t)ᴴ)ᵀ) h).trans (trim L R ha he _))

end ParticleLoss.Power
