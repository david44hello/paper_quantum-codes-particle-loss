/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Linkage.Permutation
public import ParticleLoss.Linkage.Dense
import Mathlib.Tactic

/-! # Irreducibility and uniqueness of the commuting density -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Linkage
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

theorem adjoint (T : Expansion q I) (n : ℕ) (X : Modes q) :
    sector T n Xᴴ = (sector T n X)ᴴ := by
  simp only [sector,tensor_star,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- On the symmetric sector one repeated occupation links every pair. -/
theorem sym_link (hq : 1 ≤ q) (n : ℕ) :
    Linked (fun X : Modes q => sym X n) := by
  intro B D
  let i : Fin q := ⟨0,hq⟩
  obtain ⟨hu,h⟩ := mixing hq
  refine ⟨Sym.replicate n i,(mix q)ᴴ,mix q,?_,hu,?_,dense_column _ _ (fun j => h j i) D⟩
  · rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  · change sector (symmetric (q := q) (N := n)) n (mix q)ᴴ (Sym.replicate n i) B ≠ 0
    rw [adjoint,conjTranspose_apply]
    exact star_ne_zero.mpr (dense_column (mix q) i (fun j => h j i) B)

/-- On the exterior sector relabelings link every pair of subsets. -/
theorem ext_link (q n : ℕ) : Linked (fun X : Modes q => extPower X n) := by
  intro B D
  obtain ⟨σ,h⟩ := HardCore.transitive D B
  obtain ⟨hu,he⟩ := Linkage.perm_entry σ D
  obtain ⟨hv,hb⟩ := Linkage.perm_entry 1 B
  rw [HardCore.rename_one] at hb
  rw [h] at he
  exact ⟨B,perm 1,perm σ,hv,hu,hb,he⟩

/-- Irreducibility and uniqueness of the commuting trace-one matrix on
the unrestricted boson sector. -/
theorem symmetric_irreducible (hq : 1 ≤ q) (n : ℕ) :
    Simple (fun X : Modes q => sym X n) ∧
    ∀ M, Commutes (fun X : Modes q => sym X n) M → trace M = 1 →
      M = uniform (Boson.Occ q n) := by
  have ha : Nonempty (Boson.Occ q n) := ⟨Sym.replicate n ⟨0,hq⟩⟩
  exact ⟨simple ha (symmetric_separates q n) (sym_link hq n),
    uniform_of_commutes ha (symmetric_separates q n) (sym_link hq n)⟩

/-- Irreducibility and uniqueness of the commuting trace-one matrix on
the nonempty exterior sector. -/
theorem exterior_irreducible (hn : n ≤ q) :
    Simple (fun X : Modes q => extPower X n) ∧
    ∀ M, Commutes (fun X : Modes q => extPower X n) M → trace M = 1 →
      M = uniform (Sector q n) := by
  have ha : Nonempty (Sector q n) := Fintype.card_pos_iff.mp
    (by rw [Nested.sector_card]; exact Nat.choose_pos hn)
  exact ⟨simple ha (exterior_separates q n) (ext_link q n),
    uniform_of_commutes ha (exterior_separates q n) (ext_link q n)⟩

end ParticleLoss.Linkage
