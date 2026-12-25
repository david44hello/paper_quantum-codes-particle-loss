/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Shared
import Mathlib.Tactic

/-! # Overlapping cuts determine the one-body state -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {n r : ℕ} {B : Matrix (Occ q n) (Occ q n) ℂ} {G : Occ q 1 → Occ q 1 → ℂ}

theorem coeff_ne {Z : Occ q r} {T : Occ q 1} {Y : Occ q n}
    (hY : Z.toMultiset + T.toMultiset = Y.toMultiset) :
    coeff n 1 Y.toMultiset T.toMultiset ≠ 0 := by
  have hn : 1 ≤ n := by
    have hs := congrArg Multiset.card hY
    simp only [Multiset.card_add, Sym.card_coe] at hs
    omega
  have hw : 0 < ways Y.toMultiset T.toMultiset := by
    refine prod_pos fun i _ => Nat.choose_pos ?_
    rw [← hY, Multiset.count_add]
    omega
  have hc := Nat.choose_pos hn
  unfold coeff scale
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))

def Compatible (r : ℕ) (B : Matrix (Occ q n) (Occ q n) ℂ) (G : Occ q 1 → Occ q 1 → ℂ) : Prop :=
  ∀ Z, cut q n 1 r Z * B = Matrix.of G * cut q n 1 r Z

theorem compare_row (h : Compatible r B G) {Z : Occ q r} {T : Occ q 1} {Y : Occ q n}
    (hY : Z.toMultiset + T.toMultiset = Y.toMultiset) (V : Occ q n) :
    B Y V * coeff n 1 Y.toMultiset T.toMultiset =
      ∑ U, G T U * cut q n 1 r Z U V := by
  have eq := congrArg (fun M : Matrix (Occ q 1) (Occ q n) ℂ => M T V) (h Z)
  simp only [Matrix.mul_apply, Matrix.of_apply] at eq
  exact (cut_apply (fun D => B D V) Z T Y hY).symm.trans eq

theorem compare_pair (h : Compatible r B G) {Z : Occ q r} {T U : Occ q 1} {Y V : Occ q n}
    (hY : Z.toMultiset + T.toMultiset = Y.toMultiset)
    (hV : Z.toMultiset + U.toMultiset = V.toMultiset) :
    B Y V * coeff n 1 Y.toMultiset T.toMultiset =
      G T U * coeff n 1 V.toMultiset U.toMultiset := by
  rw [compare_row h hY, sum_eq_single U]
  · simp only [cut, Matrix.of_apply, ite_eq_left hV]
  · intro S _ ne
    have miss : Z.toMultiset + S.toMultiset ≠ V.toMultiset :=
      fun e => ne (Sym.ext (add_left_cancel (e.trans hV.symm)))
    rw [cut_miss miss, mul_zero]
  · simp

theorem compare_diag (h : Compatible r B G) {Z : Occ q r} {T : Occ q 1} {Y : Occ q n}
    (hY : Z.toMultiset + T.toMultiset = Y.toMultiset) : B Y Y = G T T :=
  mul_right_cancel₀ (coeff_ne hY) (compare_pair h hY hY)

theorem compare_miss (h : Compatible r B G) {Z : Occ q r} {T : Occ q 1} {Y V : Occ q n}
    (hY : Z.toMultiset + T.toMultiset = Y.toMultiset)
    (hV : ∀ U : Occ q 1, Z.toMultiset + U.toMultiset ≠ V.toMultiset) : B Y V = 0 := by
  apply mul_right_cancel₀ (coeff_ne hY)
  rw [compare_row h hY, zero_mul]
  exact sum_eq_zero fun U _ => by rw [cut_miss (hV U), mul_zero]

/-- One row has two descriptions, indexed by the two distinguished particles.
Replacing the first by another copy of the second destroys the first cut. -/
theorem overlap (hr : 1 ≤ r) (hn : r+1 = n) (h : Compatible r B G)
    (T U : Occ q 1) : G T T = G U U ∧ (T ≠ U → G T U = 0) := by
  obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
  obtain ⟨j,rfl⟩ := (mode_bijective q).surjective U
  let W := Sym.replicate (r-1) j
  have hs : r-1+1 = r := Nat.sub_add_cancel hr
  let Zi := Boson.join hs W (mode i)
  let Zj := Boson.join hs W (mode j)
  let Y := Boson.join hn Zj (mode i)
  let V := Boson.join hn Zj (mode j)
  have hY : Zj.toMultiset + (mode i).toMultiset = Y.toMultiset := rfl
  have hY' : Zi.toMultiset + (mode j).toMultiset = Y.toMultiset :=
    add_right_comm W.toMultiset (mode i).toMultiset (mode j).toMultiset
  have hV : Zj.toMultiset + (mode j).toMultiset = V.toMultiset := rfl
  refine ⟨(compare_diag h hY).symm.trans (compare_diag h hY'), ?_⟩
  intro ne
  have miss (S : Occ q 1) : Zi.toMultiset + S.toMultiset ≠ V.toMultiset := by
    intro e
    have e' : (mode i).toMultiset + S.toMultiset =
        (mode j).toMultiset + (mode j).toMultiset := by
      apply add_left_cancel (a := W.toMultiset)
      rw [← add_assoc, ← add_assoc]
      exact e
    have mem : i ∈ (mode i).toMultiset + S.toMultiset := by simp [mode_value]
    rw [e'] at mem
    have ij : i = j := by simpa [mode_value] using mem
    exact ne (congrArg mode ij)
  have eq := compare_pair h hY hV
  rw [compare_miss h hY' miss, zero_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (coeff_ne hV)

theorem uniform_env (hr : 1 ≤ r) (hn : r+1 = n) (h : Compatible r B G)
    (ht : trace (Matrix.of G) = 1) (T U : Occ q 1) :
    G T U = if T = U then (q:ℂ)⁻¹ else 0 := by
  by_cases eq : T = U
  · subst U
    rw [ite_eq_left rfl]
    have hd : (q:ℂ) * G T T = 1 := by
      have hg (S : Occ q 1) : G S S = G T T := (overlap hr hn h S T).1
      simpa only [Matrix.trace, diag_apply, of_apply, hg, sum_const, card_univ,
        sector_card, Nat.add_sub_cancel, Nat.choose_one_right, nsmul_eq_mul] using ht
    exact eq_inv_of_mul_eq_one_left (mul_comm _ _ |>.trans hd)
  · rw [ite_eq_right eq]
    exact (overlap hr hn h T U).2 eq

theorem scalar_survivors (h : Compatible r B G)
    (tp : ∑ Z, (cut q n 1 r Z)ᴴ * cut q n 1 r Z = 1)
    (uni : ∀ T U, G T U = if T = U then (q:ℂ)⁻¹ else 0) :
    B = (q:ℂ)⁻¹ • (1 : Matrix (Occ q n) (Occ q n) ℂ) := by
  have g : Matrix.of G = (q:ℂ)⁻¹ • (1 : Matrix (Occ q 1) (Occ q 1) ℂ) := by
    ext T U
    simp only [Matrix.of_apply, uni, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  calc
    B = (∑ Z, (cut q n 1 r Z)ᴴ * cut q n 1 r Z) * B := by rw [tp, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      simp only [Matrix.mul_assoc, show ∀ Z, cut q n 1 r Z * B = Matrix.of G * cut q n 1 r Z
        from h, g, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      rw [← Finset.smul_sum, tp]

end ParticleLoss.Equality
