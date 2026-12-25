/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllLosses.Compare
public import ParticleLoss.SectorAction.Statements
import Mathlib.Tactic

/-! # Preserving only the input sector suffices for entropy invariance -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllLosses
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open ParticleLoss.Covariance ParticleLoss.Power ParticleLoss.Raw ParticleLoss.Tensor
open scoped ComplexOrder ComplexConjugate
variable {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {q N m t : ℕ} {X : Modes q}

private theorem rotated (L : Expansion q A) (ha : Raw.Isometry L m) (hx : Xᴴ * X = 1) :
    (tensor X m * embed L m)ᴴ * (tensor X m * embed L m) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tensor X m)ᴴ,
    tensor_unitary hx, Matrix.one_mul, isometric L ha]

theorem invariant_proof (T : Expansion q I) (L : Expansion q A) (R : Expansion q E)
    (hg : Groups T L R N m t V) (hc : Coords T N) (hl : Coords L m) (hr : Coords R t)
    (hi : Raw.Isometry T N) (ha : Raw.Isometry L m) (he : Raw.Isometry R t)
    (hx : Xᴴ * X = 1) (hs : Stable T N X) (lin : LinearSplit V) (hn : Normalized V)
    (M : Matrix I I ℂ) (hm : Density M) : Unchanged V (sector T N X) M := by
  obtain rfl := hg.1
  have hu := restriction T hc hi hs
  refine AllLosses.compare lin hn (sector_laws T hi hu hx X).1
    (isometric L ha) (isometric R he) (rotated L ha hx) (rotated R he hx) ?_ M hm
  intro v
  have h : embed T (m+t) *ᵥ sector T (m+t) X *ᵥ v =
      tensor X (m+t) *ᵥ embed T (m+t) *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, show embed T (m+t) * sector T (m+t) X =
      tensor X (m+t) * embed T (m+t) from hu]
  have hblock := congrArg (Power.block (m := m) (t := t)) h
  have action : Power.block (m := m) (t := t) (tensor X (m+t) *ᵥ embed T (m+t) *ᵥ v) =
      tensor X m * Power.block (m := m) (t := t) (embed T (m+t) *ᵥ v) * (tensor X t)ᵀ :=
    grouped_action X _
  rw [action, embedded_block V T L R hg hc hl hr, embedded_block V T L R hg hc hl hr] at hblock
  rw [hblock, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem hard_core_proof (ht : t ≤ N) (hx : Xᴴ * X = 1)
    (hs : Stable (squareFree (q := q) (N := N) false) N X)
    (M : Matrix (Nested.Sector q N) (Nested.Sector q N) ℂ) (hm : Density M) :
    Unchanged (Nested.splitLoss q N t false)
      (sector (squareFree (q := q) (N := N) false) N X) M := by
  refine invariant_proof (N := N) (m := N-t) (t := t) _ _ _ ?_
    (sq_coords false q N) (sq_coords false q (N-t)) (sq_coords false q t)
    (Raw.square_isometry_proof false) (Raw.square_isometry_proof false)
    (Raw.square_isometry_proof false) hx hs (square_free_linear q N t false)
    (SquareFree.normalized_split ht false) M hm
  exact ⟨Nat.sub_add_cancel ht, fun v _ _ =>
    square_group ht false v _ _ List.length_ofFn List.length_ofFn⟩

end ParticleLoss.AllLosses
