/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tensor.Permutations
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Tensor
open Finset Nested SquareFree Ordered
open scoped ComplexConjugate
variable {q N t : ℕ}

theorem split_scale (ht : t ≤ N) :
    scale N.factorial = scale (N.choose t) * scale t.factorial * scale (N-t).factorial := by
  rw [scale_mul,scale_mul,Nat.choose_mul_factorial_mul_factorial ht]

theorem split_factorials (Y E : Multiset (Fin q)) :
    multiplicity (Y+E) = Boson.ways (Y+E) E * multiplicity E * multiplicity Y := by
  unfold Ordered.multiplicity Boson.ways
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Multiset.count_add, add_comm (Y.count i)]
  have eq := Nat.choose_mul_factorial_mul_factorial
    (Nat.le_add_right (E.count i) (Y.count i))
  rw [Nat.add_sub_cancel_left] at eq
  exact eq.symm

theorem unfold_symmetric (v : Boson.Occ q N → ℂ) (L : StringOf q) (hl : L.length = N) :
    symmetric v L = scale N.factorial * (Real.sqrt (multiplicity (L : Multiset (Fin q)) : ℝ) : ℂ) *
      v (Sym.mk L (by simpa using hl)) := by
  rw [symmetric,extendBoson,dite_eq_left (by simpa using hl)]

/-- Splitting the raw tensor into two ordered groups yields the
occupation isometry, including the multiplicity factors. -/
theorem symmetric_group_proof (ht : t ≤ N) (v : Boson.Occ q N → ℂ)
    (Y E : StringOf q) (hy : Y.length = N-t) (he : E.length = t) :
    symmetric v (Y ++ E) =
      symmetric (fun A => symmetric (Boson.splitLoss q N t v A) E) Y := by
  let A : Boson.Occ q (N-t) := Sym.mk Y (by simpa using hy)
  let T : Boson.Occ q t := Sym.mk E (by simpa using he)
  have hlen : (Y++E).length = N := by rw [List.length_append,hy,he,Nat.sub_add_cancel ht]
  let B : Boson.Occ q N := Sym.mk (Y++E) (by simpa using hlen)
  have hB : A.toMultiset + T.toMultiset = B.toMultiset := rfl
  rw [unfold_symmetric v _ hlen,unfold_symmetric _ _ hy,unfold_symmetric _ _ he]
  change scale N.factorial * (Real.sqrt (multiplicity B.toMultiset : ℝ) : ℂ) * v B =
    scale (N-t).factorial * (Real.sqrt (multiplicity A.toMultiset : ℝ) : ℂ) *
    (scale t.factorial * (Real.sqrt (multiplicity T.toMultiset : ℝ) : ℂ) *
      Boson.splitLoss q N t v A T)
  rw [Boson.split_coeff v A T B hB, ← hB, split_factorials, split_scale ht,
    Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_div, div_eq_mul_inv]
  unfold scale
  ring

theorem square_group_proof (ht : t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Y E : StringOf q) (hy : Y.length = N-t) (he : E.length = t) :
    squareFree fermion v (Y ++ E) = squareFree fermion
      (fun A => squareFree fermion (splitLoss q N t fermion v A) E) Y := by
  by_cases hY : Y.Nodup
  · have cy := (List.toFinset_card_of_nodup hY).trans hy
    let A : Sector q (N-t) := ⟨Y.toFinset,cy⟩
    rw [squareFree, squareFree, ite_eq_left hY]
    conv_rhs => rw [extendSquare,dite_eq_left cy]
    by_cases hE : E.Nodup
    · have ce := (List.toFinset_card_of_nodup hE).trans he
      let T : Sector q t := ⟨E.toFinset,ce⟩
      conv_rhs => rw [squareFree, ite_eq_left hE, extendSquare, dite_eq_left ce]
      by_cases hd : (Y ++ E).Nodup
      · have hc : (Y.toFinset ∪ E.toFinset).card = N := by
          rw [← labels_append, List.toFinset_card_of_nodup hd, List.length_append,
            hy,he,Nat.sub_add_cancel ht]
        rw [ite_eq_left hd, orientations_proof fermion Y E hd, labels_append, extendSquare,
          dite_eq_left hc, splitLoss, dite_eq_left hc, split_scale ht]
        simp only [sign,parity,crossings]
        ring
      · have hc : (A.val ∪ T.val).card ≠ N := by
          intro hc
          exact hd (hY.append hE (List.disjoint_toFinset_iff_disjoint.mp
            ((join_disjoint (Nat.sub_add_cancel ht) A T).mp hc)))
        rw [ite_eq_right hd,splitLoss,dite_eq_right hc,mul_zero,mul_zero]
    · have no : ¬ (Y ++ E).Nodup := fun h => hE h.of_append_right
      rw [ite_eq_right no,squareFree,ite_eq_right hE,mul_zero]
  · have no : ¬ (Y ++ E).Nodup := fun h => hY h.of_append_left
    rw [squareFree,squareFree,ite_eq_right no,ite_eq_right hY]

end ParticleLoss.Tensor
