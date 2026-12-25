/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Power.Tensor
import Mathlib.Tactic

/-! # Identifying the restriction to an isometric sector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Power
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open scoped ComplexConjugate ComplexOrder
variable {q n m t : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {X : Matrix (Fin q) (Fin q) ℂ}

/-- The coordinate expansion of an isometric sector has orthonormal columns. -/
theorem isometric (T : Expansion q I) (hi : Raw.Isometry T n) :
    (embed T n)ᴴ * embed T n = 1 := by
  ext i j
  have h := hi (fun b => if b = j then 1 else 0) (fun b => if b = i then 1 else 0)
  simp only [Matrix.mul_apply, conjTranspose_apply, embed, Matrix.of_apply, entry,
    ← starRingEnd_apply, mul_comm (conj _), Matrix.one_apply]
  simpa [ite_mul, apply_ite (starRingEnd ℂ), eq_comm] using h

theorem embedded (T : Expansion q I) (hc : Coords T n) (v : I → ℂ) (Y : Tuple q n) :
    (embed T n *ᵥ v) Y = T v (List.ofFn Y) := (hc v Y).symm

/-- The compressed action is the actual restriction on an invariant sector. -/
theorem restriction (T : Expansion q I) (hc : Coords T n) (hi : Raw.Isometry T n)
    (hs : Stable T n X) : Realizes T n X := by
  unfold Realizes
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : I → ℂ := Pi.single i 1
  obtain ⟨w,hw⟩ := hs v
  have he : tensor X n *ᵥ (embed T n *ᵥ v) = embed T n *ᵥ w := by
    have e := funext (embedded T hc v)
    rw [e]
    exact funext fun Y => (hw Y).trans (embedded T hc w Y).symm
  change (embed T n * sector T n X) *ᵥ v = (tensor X n * embed T n) *ᵥ v
  simp only [sector, ← mulVec_mulVec, he]
  rw [mulVec_mulVec w (embed T n)ᴴ, isometric T hi, Matrix.one_mulVec]

/-- Unitarity and multiplication on invariant sectors. -/
theorem sector_laws (T : Expansion q I) (hi : Raw.Isometry T n)
    (hr : Realizes T n X) (hx : Xᴴ * X = 1) (Y : Modes q) :
    (sector T n X)ᴴ * sector T n X = 1 ∧
    sector T n (Y * X) = sector T n Y * sector T n X := by
  have he := isometric T hi
  have h : embed T n * sector T n X = tensor X n * embed T n := hr
  constructor
  · calc
      _ = (embed T n * sector T n X)ᴴ * (embed T n * sector T n X) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embed T n)ᴴ, he, Matrix.one_mul]
      _ = _ := by
        rw [h,conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tensor X n)ᴴ,
          tensor_unitary hx, Matrix.one_mul, he]
  · change _ = ((embed T n)ᴴ * tensor Y n * embed T n) * sector T n X
    rw [Matrix.mul_assoc, h, sector, tensor_mul]
    simp only [Matrix.mul_assoc]

end ParticleLoss.Power
