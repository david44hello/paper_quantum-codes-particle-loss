/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinSeries.Model
public import ParticleLoss.SpinKernel.Statements
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # The trace and adjoint coordinates at one degree -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinSeries
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

theorem killed (v : H ((n+1)+(n+1))) : down n (topMap (n+1) v) = 0 := by
  rw [← LinearMap.mem_ker,SpinKernel.kernel]
  exact ⟨v,rfl⟩

theorem step_zero (A : Op (n+1)) (h : step n A = 0) : A = 0 := by
  have hd : A ∈ LinearMap.ker (down n) := congrArg Prod.fst h
  have hp : pull (n+1) A = 0 := congrArg Prod.snd h
  rw [SpinKernel.kernel] at hd
  obtain ⟨v,rfl⟩ := hd
  rw [left_inverse _] at hp
  rw [hp,map_zero]

/-- The trace and top-spin adjoint separate operators and fill the product. -/
theorem step_bijective (n : ℕ) : Function.Bijective (step n) := by
  constructor
  · intro A B he
    apply sub_eq_zero.mp
    apply step_zero
    rw [map_sub,he,sub_self]
  · rintro ⟨B,v⟩
    obtain ⟨A,rfl⟩ := onto n B
    refine ⟨A + topMap (n+1) (v - pull (n+1) A),Prod.ext ?_ ?_⟩
    · change down n (_ + _) = down n A
      rw [map_add,killed,add_zero]
    · change pull (n+1) (_ + _) = v
      rw [map_add,left_inverse _,add_sub_cancel]

/-- Equivariance for the direct sum at one step. -/
theorem step_action (h : SU U) (A : Op (n+1)) :
    step n (act (sym U (n+1)) A) =
      (act (sym U n) (step n A).1, sym U ((n+1)+(n+1)) *ᵥ (step n A).2) := by
  exact Prod.ext (equivariant h A) (pull_action h A)

theorem vacuum_bijective : Function.Bijective (pull 0) := by
  have hd : Module.finrank ℂ (Op 0) = Module.finrank ℂ (H (0+0)) := by
    have hc : Fintype.card (Occ 2 0) = 1 :=
      (Fintype.card_congr (coord 0)).trans (Fintype.card_fin _)
    change Module.finrank ℂ (Matrix (Occ 2 0) (Occ 2 0) ℂ) = _
    rw [Module.finrank_matrix,hc,Module.finrank_self,dimension]
  have hs := (left_inverse 0).surjective
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩

end ParticleLoss.SpinSeries
