/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Cut
public import ParticleLoss.Bound.Symmetry
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem cut_apply (v : Occ q n → ℂ) (Z : Occ q r) (T : Occ q m)
    (B : Occ q n) (hb : Z.toMultiset + T.toMultiset = B.toMultiset) :
    (∑ C, cut q n m r Z T C * v C) = v B * coeff n m B.toMultiset T.toMultiset := by
  rw [sum_eq_single B]
  · simp only [cut, of_apply, ite_eq_left hb, mul_comm]
  · intro C _ hne
    have hmis : Z.toMultiset + T.toMultiset ≠ C.toMultiset :=
      fun he => hne (Sym.ext (he.symm.trans hb))
    rw [cut_miss hmis, zero_mul]
  · simp

theorem split_coeff_proof (v : Occ q N → ℂ) (Y : Occ q (N-t)) (T : Occ q t)
    (B : Occ q N) (hB : Y.toMultiset + T.toMultiset = B.toMultiset) :
    splitLoss q N t v Y T =
      v B * (Real.sqrt ((ways B.toMultiset T.toMultiset : ℝ) / N.choose t) : ℂ) := by
  unfold splitLoss
  rw [cut_apply _ _ _ B hB, Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
  simp only [coeff, scale, div_eq_mul_inv]

theorem normalized_split_proof (ht : t ≤ N) : Normalized (splitLoss q N t) := by
  intro v
  exact vector_tp (cut_tp_proof (q := q) (Nat.sub_add_cancel ht)) v

theorem binom_swap (a b c : ℕ) :
    (a+b+c).choose c * (a+b).choose b =
      (a+b+c).choose b * (a+c).choose c := by
  rw [Nat.choose_symm_of_eq_add (show a+b+c = c+(a+b) by omega),
    Nat.choose_mul (by omega : b ≤ a+b), show a+b+c-b = a+c by omega,
    Nat.add_sub_cancel, Nat.choose_symm_of_eq_add (show a+c=a+c from rfl)]

theorem ways_swap (Z T S : Multiset (Fin q)) :
    ways (Z+T+S) S * ways (Z+T) T = ways (Z+T+S) T * ways (Z+S) S := by
  unfold ways
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Multiset.count_add]
  exact binom_swap _ _ _

theorem coeff_swap (N t : ℕ) (Z T S : Multiset (Fin q)) :
    coeff N t (Z+T+S) S * coeff (N-t) t (Z+T) T =
    coeff N t (Z+T+S) T * coeff (N-t) t (Z+S) S := by
  unfold coeff
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt (ways (Z+T+S) T : ℝ) : ℂ),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← Nat.cast_mul, ways_swap]

theorem triple_entry (hh : 2*t ≤ N) (v : Occ q N → ℂ) (Z : Occ q (N-2*t))
    (T S : Occ q t) (B : Occ q N)
    (h : Z.toMultiset + T.toMultiset + S.toMultiset = B.toMultiset) :
    (cut q (N-t) t (N-2*t) Z * Matrix.of (splitLoss q N t v)) T S =
      v B * (coeff N t B.toMultiset S.toMultiset *
        coeff (N-t) t (Z.toMultiset + T.toMultiset) T.toMultiset) := by
  have hn : N-2*t+t = N-t := by omega
  let Y := join hn Z T
  have hY : Z.toMultiset + T.toMultiset = Y.toMultiset := rfl
  rw [Matrix.mul_apply]
  change (∑ C, cut q (N-t) t (N-2*t) Z T C *
    (fun D => splitLoss q N t v D S) C) = _
  rw [cut_apply (fun D => splitLoss q N t v D S) Z T Y hY]
  change (∑ C, cut q N t (N-t) Y S C * v C) * _ = _
  rw [cut_apply v Y S B h, mul_assoc, hY]

theorem swap_groups_proof (hh : 2*t ≤ N) (v : Occ q N → ℂ) (Z : Occ q (N-2*t))
    (T S : Occ q t) :
    let M := cut q (N-t) t (N-2*t) Z * Matrix.of (splitLoss q N t v)
    M T S = M S T := by
  let B : Occ q N := Sym.mk (Z.toMultiset + T.toMultiset + S.toMultiset) (by
    simp only [Multiset.card_add, Sym.card_coe]; omega)
  have h : Z.toMultiset + T.toMultiset + S.toMultiset = B.toMultiset := rfl
  have hs : Z.toMultiset + S.toMultiset + T.toMultiset = B.toMultiset :=
    (add_right_comm _ _ _).trans h
  dsimp only
  rw [triple_entry hh v Z T S B h, triple_entry hh v Z S T B hs, ← h, coeff_swap]

theorem further_split_proof (hq : 1 ≤ q) (hh : 2*t ≤ N) :
    Further (splitLoss q N t) (cut q (N-t) t (N-2*t)) (ratio q (N-t) t (N-2*t)) := by
  have hn : N-2*t+t = N-t := by omega
  have hp := cut_tp_proof (q := q) hn
  refine ⟨hp, cut_uniform_proof hq hn, ?_⟩
  intro x
  apply simulate_swap hp _ (c := 1) (by simp)
  intro Z T S
  rw [one_mul]
  exact swap_groups_proof hh x Z T S

end ParticleLoss.Boson
