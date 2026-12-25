/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Derivative
public import ParticleLoss.Successive.Trace
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

theorem derivative_trace_proof (hN : 1 ≤ N) (f g : Form q N) :
    (∑ i, ∑ Y, conj (deriv f i Y) * deriv g i Y) =
      (N : ℂ) * ∑ B, conj (f B) * g B := by
  have cp := Successive.cut_pair (Boson.cut_tp (q := q) (Nat.sub_add_cancel hN)) g f
  change (∑ Y, ∑ T, splitLoss q N 1 g Y T * conj (splitLoss q N 1 f Y T)) =
    ∑ B, g B * conj (f B) at cp
  rw [sum_comm] at cp
  let em : Fin q ≃ Occ q 1 := Equiv.ofBijective mode (mode_bijective q)
  rw [← Equiv.sum_comp em] at cp
  calc
    _ = (N:ℂ) * ∑ i : Fin q, ∑ Y, splitLoss q N 1 g Y (mode i) *
        conj (splitLoss q N 1 f Y (mode i)) := by
      simp only [deriv, annihilate, map_mul, Complex.conj_ofReal, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro Y _
      rw [mul_mul_mul_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),
        Complex.ofReal_natCast,mul_comm (conj _)]
    _ = _ := by
      rw [show (∑ i : Fin q, ∑ Y, splitLoss q N 1 g Y (mode i) *
          conj (splitLoss q N 1 f Y (mode i))) = _ from cp]
      simp only [mul_comm (g _) (conj _)]

theorem mode_sum (h : Geometry G N) (e : Fin q ≃ G) [DecidableEq G]
    {u v : Rows e N → ℂ} {U V : Table q N}
    (hu : Pattern e N u U) (hv : Pattern e N v V) (i j : Fin q) :
    (∑ Y, conj (U i Y) * V j Y) = if i = j then ∑ Z, conj (u Z) * v Z else 0 := by
  rw [← Equiv.sum_comp (coord h e), Fintype.sum_prod_type]
  change (∑ Z : Rows e N, ∑ l : Fin q,
    conj (U i (label e N (Z,l))) * V j (label e N (Z,l))) = _
  unfold Pattern at hu hv
  by_cases eq : i = j
  · subst j
    simp [hu,hv,apply_ite,ite_mul]
  · simp [hu,hv,apply_ite,ite_mul,eq,Ne.symm eq]

theorem scalar_gram_proof (h : Geometry G N) (e : Fin q ≃ G) {f g : Form q N}
    (hf : Fixed e f) (hg : Fixed e g) (i j : Fin q) :
    (∑ Y, conj (deriv f i Y) * deriv g j Y) =
      if i = j then ((N : ℂ) / q) * ∑ B, conj (f B) * g B else 0 := by
  classical
  have hn : 1 ≤ N := by have := geometry_size h; omega
  obtain ⟨u,hu⟩ := ((tables_proof h e _).mp ((derivative_proof h e _).mp hf)).exists
  obtain ⟨v,hv⟩ := ((tables_proof h e _).mp ((derivative_proof h e _).mp hg)).exists
  have tr := derivative_trace_proof hn f g
  simp_rw [mode_sum h e hu hv] at tr
  simp only [↓reduceIte, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tr
  rw [mode_sum h e hu hv]
  have hp : 0 < q := Nat.zero_lt_of_lt (e.symm 0).isLt
  have ne : (q:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  split
  · apply mul_left_cancel₀ ne
    rw [tr, ← mul_assoc, mul_div_cancel₀ _ ne]
  · rfl

end ParticleLoss.Invariant
