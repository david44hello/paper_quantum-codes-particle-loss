/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Layers.Orthogonal
import Mathlib.Tactic

/-! # The scalar component -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Layers
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem lift_one (q n : ℕ) :
    raiseBoth q n 1 = ((n:ℂ)+1) • (1 : Endo q (n+1)) := by
  change (∑ i : Fin q, (ann n i)ᴴ * 1 * ann n i) = _
  simpa only [gen,Nat.cast_succ,Matrix.mul_one] using total q (n+1)

theorem contract_one (q n : ℕ) : contract q n 1 = ((n:ℂ)+q) • (1 : Endo q n) := by
  change (∑ i : Fin q, ann n i * 1 * (ann n i)ᴴ) = _
  simp only [Matrix.mul_one,ccr,↓reduceIte,sum_add_distrib,total,sum_const,card_univ,
    Fintype.card_fin,add_smul,Nat.cast_smul_eq_nsmul]

theorem identity_eigen (q n : ℕ) :
    composite q n 1 = (value q n 0 : ℂ) • (1 : Endo q n) := by
  cases n with
  | zero => simp [composite,value]
  | succ n =>
    rw [composite,LinearMap.comp_apply,contract_one,map_smul,lift_one,smul_smul]
    congr 1
    unfold value
    push_cast
    ring

theorem scalar_form (X : Endo q n) : ∃ a : ℂ, part q n 0 X = a • (1 : Endo q n) := by
  induction n with
  | zero =>
    refine ⟨X 0 0,?_⟩
    ext Y Z
    rw [Subsingleton.elim Y 0,Subsingleton.elim Z 0]
    simp [part]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (contract q n X)
    rw [lower (Nat.zero_le n),ha,map_smul,lift_one,smul_smul,smul_smul]
    exact ⟨_,rfl⟩

/-- The zero layer is the scalar projection. -/
theorem scalar (hq : 2 ≤ q) (X : Endo q n) :
    part q n 0 X = (trace X / (dimSym q n : ℂ)) • (1 : Endo q n) := by
  obtain ⟨a,ha⟩ := scalar_form X
  have ht := pairing hq (Nat.zero_le n) X 1 (identity_eigen q n)
  rw [ha,hs,hs,conjTranspose_one,Matrix.one_mul,Matrix.one_mul,trace_smul,trace_one,
    sector_card,smul_eq_mul] at ht
  have hn : (dimSym q n : ℂ) ≠ 0 := by exact_mod_cast (dim_pos (by omega : 1 ≤ q) n).ne'
  rw [ha,(div_eq_iff hn).mpr ht.symm]

end ParticleLoss.Layers
