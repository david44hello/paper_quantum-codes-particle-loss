/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinSeries.Step
import Mathlib.Tactic

/-! # Decomposing every degree into its integer spins -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinSeries
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

def vacuum : Blocks 0 ≃ₗ[ℂ] H (0+0) :=
  LinearEquiv.piUnique ℂ (fun j : Fin 1 => H (j.val+j.val))

def peel (n : ℕ) : Blocks (n+1) ≃ₗ[ℂ] H ((n+1)+(n+1)) × Blocks n where
  toEquiv := (Fin.snocEquiv fun j : Fin (n+1+1) => H (j.val+j.val)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def series : ∀ n, Op n ≃ₗ[ℂ] Blocks n
  | 0 => (LinearEquiv.ofBijective (pull 0) vacuum_bijective).trans vacuum.symm
  | n+1 => (LinearEquiv.ofBijective (step n) (step_bijective n)).trans
      ((LinearEquiv.prodComm ℂ _ _).trans
        (((LinearEquiv.refl ℂ _).prodCongr (series n)).trans (peel n).symm))

theorem coordinates (A : Op (n+1)) :
    peel n (series (n+1) A) = (pull (n+1) A, series n (down n A)) := by
  rw [series]
  exact (peel n).apply_symm_apply (pull (n+1) A, series n (down n A))

theorem lower (n : ℕ) (A : Op (n+1)) (j : Fin (n+1)) :
    series (n+1) A j.castSucc = series n (down n A) j :=
  congrFun (congrArg Prod.snd (coordinates A)) j

theorem highest (n : ℕ) (A : Op n) : series n A (Fin.last n) = pull n A := by
  cases n with
  | zero =>
    rw [series]
    exact vacuum.apply_symm_apply (pull 0 A)
  | succ n => exact congrArg Prod.fst (coordinates A)

theorem series_rotates (n : ℕ) : rotates n (series n) := by
  induction n with
  | zero =>
    intro U h A j
    rw [show j = Fin.last 0 by omega,highest,highest]
    exact pull_action h A
  | succ n ih =>
    intro U h A j
    induction j using Fin.lastCases with
    | last =>
      rw [highest,highest]
      exact pull_action h A
    | cast j =>
      rw [lower,lower,equivariant h]
      exact ih U h (down n A) j

/-- A simultaneous choice of isomorphisms in all degrees. The partial
trace deletes the highest block, whose coordinate is the explicit adjoint. -/
theorem decomposition :
    ∃ E : ∀ n, Op n ≃ₗ[ℂ] Blocks n,
      (∀ n, rotates n (E n)) ∧
      (∀ n (A : Op (n+1)) (j : Fin (n+1)), E (n+1) A j.castSucc = E n (down n A) j) ∧
      ∀ n (A : Op n), E n A (Fin.last n) = pull n A := by
  exact ⟨series,series_rotates,lower,highest⟩

/-- The factors are irreducible and pairwise inequivalent. -/
theorem multiplicity_one (n : ℕ) :
    (∃ E : Op n ≃ₗ[ℂ] Blocks n, rotates n E) ∧
    (∀ j : Fin (n+1), Rotation.Irreducible (j.val+j.val)) ∧
    ∀ i j : Fin (n+1), i ≠ j → ¬ Rotation.Equivalent (i.val+i.val) (j.val+j.val) := by
  refine ⟨⟨series n, series_rotates n⟩,fun j => Rotation.irreducible _,?_⟩
  intro i j h
  exact Rotation.inequivalent (by omega)

end ParticleLoss.SpinSeries
