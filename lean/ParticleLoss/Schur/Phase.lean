/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Schur.Criterion
import Mathlib.Tactic

/-! # Single-mode diagonal actions on the two sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Schur
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

theorem tensor_turn (i : Fin q) (z : ℂ) (n : ℕ) :
    tensor (turn i z) n =
      diagonal fun Y : Tuple q n => z ^ (List.ofFn Y : Multiset (Fin q)).count i := by
  ext Y Z
  by_cases e : Y = Z
  · subst Z
    rw [diagonal_apply_eq]
    let f := fun j => if j = i then z else 1
    have h := Multiset.prod_map_eq_pow_single (m := (List.ofFn Y : Multiset (Fin q))) (f := f) i
      (fun j h _ => ite_eq_right h)
    simpa only [tensor, of_apply,turn,diagonal_apply_eq,Multiset.map_coe,Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn,Function.comp_apply,f,ite_true] using h
  · rw [diagonal_apply_ne _ e]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    exact prod_eq_zero (mem_univ j) (diagonal_apply_ne _ hj)

theorem phase_matrix (T : Expansion q I) (hi : Raw.Isometry T n) (i : Fin q)
    (z : ℂ) (w : I → ℂ)
    (he : ∀ (Y : Tuple q n) (B : I), entry T Y B ≠ 0 →
      w B = z ^ (List.ofFn Y : Multiset (Fin q)).count i) :
    sector T n (turn i z) = diagonal w := by
  have h : tensor (turn i z) n * embed T n = embed T n * diagonal w := by
    ext Y B
    rw [tensor_turn, diagonal_mul, mul_diagonal,embed,of_apply]
    by_cases hb : entry T Y B = 0
    · rw [hb,zero_mul,mul_zero]
    rw [he Y B hb,mul_comm]
  rw [sector, Matrix.mul_assoc,h,← Matrix.mul_assoc,isometric T hi, Matrix.one_mul]

/-- A one-mode phase detects the multiplicity of that mode. -/
theorem sym_turn (i : Fin q) (z : ℂ) (n : ℕ) :
    sym (turn i z) n = diagonal fun B : Boson.Occ q n => z ^ B.toMultiset.count i := by
  refine phase_matrix _ Raw.boson_isometry_proof i z _ ?_
  intro Y B h
  rw [entry,sym_at] at h
  by_cases e : occ Y = B
  · subst B; rfl
  simp [e] at h

/-- A one-mode phase detects membership in an exterior occupation. -/
theorem ext_turn (i : Fin q) (z : ℂ) (n : ℕ) :
    extPower (turn i z) n = diagonal fun B : Sector q n => z ^ B.val.val.count i := by
  refine phase_matrix _ (Raw.square_isometry_proof true) i z _ ?_
  intro Y B h
  by_cases hy : (List.ofFn Y).Nodup
  · let Z : Distinct q n := ⟨Y,hy⟩
    rw [entry, alt_at _ Z] at h
    have he : labels Z = B := by
      by_contra he
      simp [he] at h
    rw [← he]
    change z ^ (List.ofFn Y).toFinset.val.count i = _
    rw [List.toFinset_val,List.dedup_eq_self.mpr hy]
  · simp only [entry,squareFree,ite_eq_right hy,ne_eq,not_true_eq_false] at h

theorem turn_unitary (i : Fin q) {z : ℂ} (hn : ‖z‖ = 1) :
    (turn i z)ᴴ * turn i z = 1 := by
  ext j k
  rw [turn, mul_diagonal,conjTranspose_apply]
  by_cases h : j = k
  · subst k
    rw [diagonal_apply_eq,Matrix.one_apply_eq,← starRingEnd_apply]
    by_cases e : j = i <;> simp [e,Complex.conj_mul',hn]
  rw [diagonal_apply_ne _ (Ne.symm h),star_zero,zero_mul,Matrix.one_apply_ne h]

theorem separate (b : I → Multiset (Fin q)) (hb : Function.Injective b)
    (cnt : ∀ B, (b B).card = n)
    (h : ∀ i z, D (turn i z) = diagonal fun B => z ^ (b B).count i) : Separates D := by
  intro Y Z ne
  have hne : ¬∀ i, (b Y).count i = (b Z).count i := fun a => ne (hb (Multiset.ext.mpr a))
  push Not at hne
  obtain ⟨i,hi⟩ := hne
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (n+1) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  refine ⟨turn i z, _,turn_unitary i (hz.norm'_eq_one (Nat.succ_ne_zero n)),h i z,?_⟩
  have lt (B : I) : (b B).count i < n+1 :=
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq (cnt B))
  exact fun e => hi (hz.pow_inj (lt Y) (lt Z) e)

/-- Symmetric occupations have distinct unitary phase characters. -/
theorem symmetric_separates (q n : ℕ) :
    Separates (fun X : Modes q => sym X n) := by
  exact separate (fun B => B.toMultiset) (fun _ _ h => Sym.ext h)
    (fun B => B.property) (fun i z => sym_turn i z n)

/-- Exterior occupations have distinct unitary phase characters. -/
theorem exterior_separates (q n : ℕ) :
    Separates (fun X : Modes q => extPower X n) := by
  exact separate (fun B => B.val.val)
    (fun _ _ h => Subtype.ext (Finset.val_injective h))
    (fun B => B.property) (fun i z => ext_turn i z n)

end ParticleLoss.Schur
