/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Linkage.Model
public import ParticleLoss.Schur.Statements
import Mathlib.Tactic

/-! # A mixing unitary for symmetric occupations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Linkage
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

/-- A unitary with no zero entries in any positive dimension. -/
theorem mixing (hq : 1 ≤ q) :
    (mix q)ᴴ * mix q = 1 ∧ ∀ i j, mix q i j ≠ 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (show 0 < q from hq).ne'
  let c := (Complex.I - 1) / (q:ℂ)
  have he : c + conj c + q * (conj c * c) = 0 := by
    simp only [c, map_div₀, map_sub,map_one, map_natCast,Complex.conj_I]
    field_simp
    linear_combination -Complex.I_sq
  constructor
  · unfold mix
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,conjTranspose_apply,
      ← starRingEnd_apply, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (_ + c) + (conj c + q * (conj c * c)) = _
    linear_combination he
  · intro i j hz
    have hi := congrArg Complex.im hz
    simp only [mix,Matrix.add_apply,Matrix.one_apply,of_apply, Complex.add_im,
      Complex.div_im,Complex.sub_im,Complex.one_im,Complex.I_im, Complex.natCast_re,
      Complex.natCast_im, Complex.zero_im,Complex.normSq_apply] at hi
    split at hi <;> simp at hi <;> omega

theorem occ_onto (B : Boson.Occ q n) : ∃ Y, occ Y = B := by
  obtain ⟨Y,hY⟩ := enumerate (n := n) B.toMultiset.toList (by simp)
  refine ⟨Y,Sym.ext ?_⟩
  change (List.ofFn Y : Multiset (Fin q)) = B.toMultiset
  rw [hY,Multiset.coe_toList]

theorem repeat_iff (Z : Tuple q n) (i : Fin q) :
    occ Z = Sym.replicate n i ↔ Z = fun _ => i := by
  rw [Sym.eq_replicate]
  constructor
  · intro h
    exact funext fun j => h (Z j) (show Z j ∈ List.ofFn Z from List.mem_ofFn.mpr ⟨j,rfl⟩)
  · rintro rfl b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show b ∈ List.ofFn (fun _ : Fin n => i) from hb)
    rfl

/-- The image of a fully repeated occupation under a dense unitary
has nonzero amplitude at every occupation. -/
theorem dense_column (X : Modes q) (i : Fin q) (hx : ∀ j, X j i ≠ 0) (B : Boson.Occ q n) :
    sym X n B (Sym.replicate n i) ≠ 0 := by
  obtain ⟨Y,rfl⟩ := occ_onto B
  let v : Boson.Occ q n → ℂ := Pi.single (Sym.replicate n i) 1
  have hi : Raw.Isometry (symmetric (q := q) (N := n)) n := Raw.boson_isometry_proof
  have hr := restriction _ (sym_coords q n) hi (symmetric_stable X n)
  have h := congrArg (fun B => (B *ᵥ v) Y) hr
  simp only [← mulVec_mulVec,embedded _ (sym_coords q n),sym_at] at h
  have hvec : (sector (symmetric (q := q) (N := n)) n X *ᵥ v) (occ Y) =
      sym X n (occ Y) (Sym.replicate n i) := by
    rw [show v = Pi.single (Sym.replicate n i) 1 from rfl,mulVec_single_one]; rfl
  rw [hvec] at h
  have hn : (tensor X n *ᵥ (embed (symmetric (q := q) (N := n)) n *ᵥ v)) Y ≠ 0 := by
    rw [mulVec,dotProduct,sum_eq_single (fun _ => i)]
    · rw [embedded _ (sym_coords q n), sym_at]
      have hx' : ∏ j, X (Y j) i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hx (Y j)
      refine mul_ne_zero hx' (mul_ne_zero (factor_ne _) ?_)
      simp only [v,Pi.single_apply,repeat_iff,ite_true,one_ne_zero,ne_eq,not_false_eq_true]
    · intro Z _ hz
      rw [embedded _ (sym_coords q n), sym_at]
      simp [v,repeat_iff,hz]
    · simp
  exact right_ne_zero_of_mul (h.symm ▸ hn)

end ParticleLoss.Linkage
