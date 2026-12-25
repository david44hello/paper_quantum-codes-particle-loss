/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Forms.Model
import Mathlib.Tactic

/-! # The fixed-degree polynomial space and Fock inner product -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Forms
open Finset Boson Center Invariant
open scoped ComplexConjugate
variable {q N : ℕ} {G : Type} [AddCommGroup G]

theorem factor_ne (B : Occ q N) : factor B ≠ 0 := by
  have hm : 0 < Ordered.multiplicity B.toMultiset := prod_pos fun _ _ => Nat.factorial_pos _
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'

theorem degree (B : Occ q N) : B.toMultiset.toFinsupp.degree = N := by
  exact (Multiset.toFinsupp_sum_eq B.toMultiset).trans Sym.card_coe

theorem index_of_degree (m : Fin q →₀ ℕ) (hm : m.degree = N) :
    ∃ B : Occ q N, B.toMultiset.toFinsupp = m :=
  ⟨Sym.mk m.toMultiset ((Finsupp.card_toMultiset m).trans hm), Finsupp.toMultiset_toFinsupp m⟩

theorem on_degree (f : Form q N) (B : Occ q N) :
    (polynomial f).coeff B.toMultiset.toFinsupp = f B / factor B := by
  have h (C : Occ q N) : C.toMultiset.toFinsupp = B.toMultiset.toFinsupp ↔ C = B :=
    Multiset.toFinsupp.injective.eq_iff.trans Sym.coe_inj
  simp [polynomial,h]

theorem off_degree (f : Form q N) (m : Fin q →₀ ℕ) (hm : m.degree ≠ N) :
    (polynomial f).coeff m = 0 := by
  have h (B : Occ q N) : B.toMultiset.toFinsupp ≠ m := by
    intro he
    exact hm (he ▸ degree B)
  simp [polynomial,h]

theorem read_back_proof (f : Form q N) :
    coordinates N (polynomial f) = f := by
  funext B
  rw [coordinates,on_degree,mul_div_cancel₀ _ (factor_ne B)]

theorem project (p : Poly q) (N : ℕ) :
    polynomial (coordinates N p) = MvPolynomial.homogeneousComponent N p := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases he : m.degree = N
  · obtain ⟨B,rfl⟩ := index_of_degree m he
    rw [ite_eq_left he,on_degree,coordinates,mul_div_cancel_left₀ _ (factor_ne B)]
  · rw [ite_eq_right he,off_degree _ _ he]

theorem homogeneous_proof (p : Poly q) (N : ℕ) :
    p.IsHomogeneous N ↔ polynomial (coordinates N p) = p := by
  rw [project]
  refine ⟨MvPolynomial.homogeneousComponent_eq_self, fun h => ?_⟩
  exact h ▸ MvPolynomial.homogeneousComponent_isHomogeneous N p

theorem monomial_proof (B : Occ q N) :
    polynomial (fun C => if C = B then 1 else 0) =
      MvPolynomial.monomial B.toMultiset.toFinsupp ((factor B)⁻¹) := by
  unfold polynomial
  rw [sum_eq_single B]
  · simp
  · intro C _ h
    simp [h]
  · simp

theorem isometry_proof (f g : Form q N) :
    pairing N (polynomial f) (polynomial g) = ∑ B, conj (f B) * g B := by
  unfold pairing
  apply sum_congr rfl
  intro B _
  have hc : conj (factor B) = factor B := Complex.conj_ofReal _
  have hm : (Ordered.multiplicity B.toMultiset : ℂ) = factor B * factor B := by
    rw [factor, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [on_degree,on_degree,map_div₀,hc,hm]
  have ne := factor_ne B
  field_simp

theorem orthonormal_proof (B C : Occ q N) :
    pairing N (MvPolynomial.monomial B.toMultiset.toFinsupp ((factor B)⁻¹))
      (MvPolynomial.monomial C.toMultiset.toFinsupp ((factor C)⁻¹)) =
      if B = C then 1 else 0 := by
  rw [← monomial_proof B,← monomial_proof C,isometry_proof]
  by_cases he : B = C <;> simp [apply_ite,he,eq_comm]

end ParticleLoss.Forms
