/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Layers.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The orthogonal projections onto the full eigenspaces -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Layers
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem symmetry (X Y : Endo q n) : star (hs X Y) = hs Y X := by
  rw [hs,hs,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

open scoped ComplexOrder in
theorem hs_zero (X : Endo q n) : hs X X = 0 ↔ X = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem selfadjoint (X Y : Endo q n) :
    hs (composite q n X) Y = hs X (composite q n Y) := by
  cases n with
  | zero => simp [hs,composite]
  | succ n =>
    rw [composite,LinearMap.comp_apply,LinearMap.comp_apply,duality,
      ← symmetry (raiseBoth q n _) X,duality,symmetry]

theorem orth {i : ℕ} (hq : 2 ≤ q) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    (X Y : Endo q n) (hx : composite q n X = (value q n i : ℂ) • X)
    (hy : composite q n Y = (value q n j : ℂ) • Y) : hs X Y = 0 := by
  have ne : (value q n i : ℂ) ≠ (value q n j : ℂ) := by
    apply Complex.ofReal_injective.ne
    rcases lt_or_gt_of_ne hne with lt|gt
    · exact (strict hq lt hj).ne'
    · exact (strict hq gt hi).ne
  have he := selfadjoint X Y
  rw [hx,hy,hs,hs,conjTranspose_smul,show star (value q n i : ℂ) = _ from
    Complex.conj_ofReal _,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul] at he
  exact (mul_eq_zero.mp (show ((value q n i : ℂ) - value q n j) * hs X Y = 0 by
    rw [sub_mul,sub_eq_zero];exact he)).resolve_left (sub_ne_zero.mpr ne)

/-- Projection against a vector in the given eigenspace. -/
theorem pairing (hq : 2 ≤ q) (hj : j ≤ n) (X Y : Endo q n)
    (h : composite q n Y = (value q n j : ℂ) • Y) :
    hs Y (part q n j X) = hs Y X := by
  have he : hs Y X = ∑ i ∈ range (n+1), hs Y (part q n i X) := by
    simp only [hs,← trace_sum,← Matrix.mul_sum,complete]
  rw [he,sum_eq_single j]
  · intro i hi hne
    exact orth hq hj (Nat.le_of_lt_succ (mem_range.mp hi)) (Ne.symm hne) Y _ h (eigen hq (Nat.le_of_lt_succ (mem_range.mp hi)) X)
  · exact fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

theorem different (hq : 2 ≤ q) {i : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    (X : Endo q n) (h : composite q n X = (value q n j : ℂ) • X) : part q n i X = 0 := by
  rw [← hs_zero,pairing hq hi X _ (eigen hq hi X)]
  exact orth hq hi hj hne _ X (eigen hq hi X) h

/-- The projections fix their full eigenspaces. -/
theorem fixes (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n)
    (h : composite q n X = (value q n j : ℂ) • X) : part q n j X = X := by
  have he := complete X
  rw [sum_eq_single j] at he
  · exact he
  · exact fun i hi hne => different hq (Nat.le_of_lt_succ (mem_range.mp hi)) hj hne X h
  · exact fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

/-- Orthogonality including the idempotent case. -/
theorem mutually (hq : 2 ≤ q) {i : ℕ} (hi : i ≤ n) (hj : j ≤ n) (X : Endo q n) :
    part q n i (part q n j X) = if i = j then part q n j X else 0 := by
  split
  · subst i
    exact fixes hq hj _ (eigen hq hj X)
  · exact different hq hi hj (by assumption) _ (eigen hq hj X)

end ParticleLoss.Layers
