/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rotation.Dual
import Mathlib.Tactic

/-! # Signed reversal in binary coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rotation
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexConjugate
variable {n m : ℕ} {U : Modes 2}

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem J_factors : J = Schur.turn (q := 2) 1 (-1) * Linkage.perm flip := by
  ext i j
  rw [Schur.turn, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [Linkage.perm,flip,J,Equiv.swap_apply_def]

theorem flip_count (Y : Raw.Tuple 2 n) :
    index (occ (flip ∘ Y)) = n - index (occ Y) := by
  have he : (occ (flip ∘ Y)).toMultiset = (occ Y).toMultiset.map flip := by
    change (List.ofFn (flip ∘ Y) : Multiset (Fin 2)) =
      (List.ofFn Y : Multiset (Fin 2)).map flip
    rw [Multiset.map_coe,List.map_ofFn]
  have h := Binary.other (occ Y)
  rw [index, he, ← show flip 0 = 1 from Equiv.swap_apply_left _ _,
    Multiset.count_map_eq_count' _ _ flip.injective]
  omega

theorem J_tensor (Y : Raw.Tuple 2 n) (v : Raw.Tuple 2 n → ℂ) :
    (tensor J n *ᵥ v) Y = (-1 : ℂ)^index (occ Y) * v (flip ∘ Y) := by
  rw [J_factors,tensor_mul,← mulVec_mulVec,Schur.tensor_turn]
  have he (f : Raw.Tuple 2 n → ℂ) (w : Raw.Tuple 2 n → ℂ) :
      (diagonal f *ᵥ w) Y = f Y * w Y := by simp [mulVec,dotProduct,diagonal,ite_mul]
  rw [he, Linkage.perm_tensor]
  rfl

/-- In physical coordinates the dual-to-original unitary reverses the
index and signs alternate, with no conjugation of the input. -/
theorem signed (x : TwoMode.Word) (Y : Occ 2 n) :
    (reverse n *ᵥ physical n x) Y =
      root n (index Y) * ((-1 : ℂ)^index Y * x (n-index Y)) := by
  obtain ⟨Z,rfl⟩ := Linkage.occ_onto Y
  have hr := restriction _ (Raw.sym_coords 2 n) Raw.boson_isometry_proof (symmetric_stable J n)
  unfold Realizes at hr
  have h := congrArg (fun M => (M *ᵥ physical n x) Z) hr
  simp only [← mulVec_mulVec,J_tensor,embedded _ (Raw.sym_coords 2 n)] at h
  rw [sym_at,ordered,flip_count] at h
  apply mul_left_cancel₀ (factor_ne (occ Z))
  rw [← mul_assoc (factor (occ Z)) (root _ _),cancellation,one_mul]
  exact h

end ParticleLoss.Rotation
