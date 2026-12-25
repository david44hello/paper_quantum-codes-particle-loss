/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Annihilation
import Mathlib.Tactic

/-! # The support of a nonnegative saturated basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Occ q N → ℂ}

theorem survivor_entry (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (Y V : Occ q (N-1)) :
    (∑ k, ∑ T, splitLoss q N 1 (W k) Y T * conj (splitLoss q N 1 (W k) V T)) =
      if Y = V then (q:ℂ)⁻¹ else 0 := by
  have hs := congrArg (fun M : Matrix (Occ q (N-1)) (Occ q (N-1)) ℂ => M Y V)
    (raw_balance hq hN h eq).2
  simpa only [survivorSum, output, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    conjTranspose_apply, ← starRingEnd_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero] using hs

theorem covers (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (Y : Occ q (N-1)) :
    ∃ (k : Fin K) (i : Fin q) (B : Occ q N), Y.toMultiset + {i} = B.toMultiset ∧ W k B ≠ 0 := by
  have e := survivor_entry hq hN h eq Y Y
  rw [ite_eq_left rfl] at e
  by_contra! nope
  have z (k : Fin K) (T : Occ q 1) : splitLoss q N 1 (W k) Y T = 0 := by
    obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
    let B := Boson.join (Nat.sub_add_cancel (show 1 ≤ N by omega)) Y (mode i)
    have hb : Y.toMultiset + (mode i).toMultiset = B.toMultiset := rfl
    rw [split_coeff _ _ _ B hb, nope k i B hb, zero_mul]
  have ne : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp only [z, zero_mul, sum_const_zero] at e
  exact inv_ne_zero ne e.symm

theorem split_nonneg (hN : 1 ≤ N) (hw : Nonnegative W) (k : Fin K)
    (Y : Occ q (N-1)) (T : Occ q 1) :
    ∃ x : ℝ, 0 ≤ x ∧ splitLoss q N 1 (W k) Y T = (x:ℂ) := by
  let B := Boson.join (Nat.sub_add_cancel hN) Y T
  have hb : Y.toMultiset + T.toMultiset = B.toMultiset := rfl
  obtain ⟨x,hx,hk⟩ := hw k B
  rw [split_coeff _ _ _ B hb, hk, ← Complex.ofReal_mul]
  exact ⟨_,by positivity,rfl⟩

/-- Off-diagonal survivor entries vanish. Every summand is nonnegative,
so a fixed logical word and lost mode cannot contribute at two rows. -/
theorem singleton_column (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (hw : Nonnegative W) (k : Fin K) (i : Fin q)
    (Y V : Occ q (N-1)) (ne : Y ≠ V) (nz : annihilate (W k) i Y ≠ 0) :
    annihilate (W k) i V = 0 := by
  let term := fun l T =>
    (splitLoss q N 1 (W l) Y T * conj (splitLoss q N 1 (W l) V T)).re
  have pos (l : Fin K) (T : Occ q 1) : 0 ≤ term l T := by
    obtain ⟨x,hx,ex⟩ := split_nonneg (by omega) hw l Y T
    obtain ⟨y,hy,ey⟩ := split_nonneg (by omega) hw l V T
    simpa [term,ex,ey] using mul_nonneg hx hy
  have sum : ∑ l, ∑ T, term l T = 0 := by
    have e := congrArg Complex.re (survivor_entry hq hN h eq Y V)
    simpa only [term, Complex.re_sum, ite_eq_right ne, Complex.zero_re] using e
  have row := (sum_eq_zero_iff_of_nonneg fun l _ => sum_nonneg fun T _ => pos l T).mp
    sum k (mem_univ _)
  have entry := (sum_eq_zero_iff_of_nonneg fun T _ => pos k T).mp row (mode i) (mem_univ _)
  obtain ⟨x,_,ex⟩ := split_nonneg (by omega) hw k Y (mode i)
  obtain ⟨y,_,ey⟩ := split_nonneg (by omega) hw k V (mode i)
  have xy : x * y = 0 := by simpa [term,ex,ey] using entry
  have hx : x ≠ 0 := by
    intro bad
    exact nz (by simp [annihilate, ex, bad])
  simp [annihilate, ey, (mul_eq_zero.mp xy).resolve_left hx]

end ParticleLoss.Equality
