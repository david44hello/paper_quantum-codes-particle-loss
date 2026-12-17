/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Support
import Mathlib.Tactic

/-! # Why a saturated nonnegative basis cannot exist -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Occ q N → ℂ}

/-- A positive occupation supplies the entire norm of that loss image. -/
theorem occupied_norm (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (hw : Nonnegative W)
    (k : Fin K) (B : Occ q N) (nz : W k B ≠ 0) (i : Fin q) (hi : 0 < B.toMultiset.count i) :
    (B.toMultiset.count i : ℂ) * (conj (W k B) * W k B) = (N:ℂ) / q := by
  have mem := Multiset.count_pos.mp hi
  let Y : Occ q (N-1) := Sym.mk (B.toMultiset.erase i)
    (by rw [Multiset.card_erase_of_mem mem, Sym.card_coe, Nat.pred_eq_sub_one])
  have parent : Y.toMultiset + {i} = B.toMultiset :=
    Multiset.add_singleton_eq_iff.mpr ⟨mem,rfl⟩
  have entry := annihilate_entry (W k) i Y B parent
  have nz' : annihilate (W k) i Y ≠ 0 := by
    rw [entry]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) nz
  have gram := annihilation_gram hq hN h eq k k i i
  rw [sum_eq_single Y, ite_eq_left ⟨rfl,rfl⟩] at gram
  · rw [entry, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast] at gram
    exact gram
  · intro V _ ne
    rw [singleton_column hq hN h eq hw k i Y V ne.symm nz', mul_zero]
  · simp

theorem counts_equal (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) (hw : Nonnegative W)
    (k : Fin K) (B : Occ q N) (nz : W k B ≠ 0) (i j : Fin q)
    (hi : 0 < B.toMultiset.count i) (hj : 0 < B.toMultiset.count j) :
    B.toMultiset.count i = B.toMultiset.count j := by
  have ne : conj (W k B) * W k B ≠ 0 := mul_ne_zero (by simpa using nz) nz
  have same := (occupied_norm hq hN h eq hw k B nz i hi).trans
    (occupied_norm hq hN h eq hw k B nz j hj).symm
  exact_mod_cast mul_right_cancel₀ ne same

/-- A survivor with counts N−2 and 1 has no possible parent with all
positive multiplicities equal, wherever the lost particle is restored. -/
theorem nonnegative_obstruction (hq : 2 ≤ q) (hN : 5 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) : ¬ Nonnegative W := by
  intro hw
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  let Y : Occ q (N-1) := Sym.mk (Multiset.replicate (N-2) i + {j}) (by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
    omega)
  obtain ⟨k,t,B,parent,nz⟩ := covers (by omega) (by omega) h eq Y
  have he : B.toMultiset = Multiset.replicate (N-2) i + {j} + {t} := parent.symm
  have ci : N-2 ≤ B.toMultiset.count i := by
    rw [he, Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self]
    omega
  have cj : 1 ≤ B.toMultiset.count j ∧ B.toMultiset.count j ≤ 2 := by
    rw [he, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_singleton_self, Multiset.count_singleton, ite_eq_right ne]
    split <;> omega
  have same := counts_equal (by omega) (by omega) h eq hw k B nz i j (by omega) cj.1
  omega

end ParticleLoss.Equality
