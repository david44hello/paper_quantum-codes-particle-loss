/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype A] [DecidableEq A]

variable {S : Type} [Fintype S] {V : Split I A E} {W : Fin K → I → ℂ}
variable {U : Recovery K A S}

theorem sum_squares_zero {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℂ)
    (h : (∑ i, ∑ j, f i j * conj (f i j)) = 0) (i : α) (j : β) : f i j = 0 := by
  have hz : (∑ a, ∑ b, Complex.normSq (f a b)) = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero, Complex.mul_conj] using h
  have row := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (fun b _ => Complex.normSq_nonneg (f a b)))).mp hz i (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun b _ => Complex.normSq_nonneg (f i b))).mp row j (mem_univ _))

theorem decode_pair (h : TP U) (X Y : A → E → ℂ) (e f : E) :
    (∑ s, ∑ j, decode U X s j e * conj (decode U Y s j f)) = marginal X Y e f := by
  have expand (s : S) (j : Fin K) :
      decode U X s j e * conj (decode U Y s j f) =
        ∑ a, ∑ b, (U s j a * conj (U s j b)) * (X a e * conj (Y b f)) := by
    unfold decode
    rw [map_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intros
    rw [map_mul]
    ring
  simp_rw [expand]
  have swap (g : S → Fin K → A → A → ℂ) :
      (∑ s, ∑ j, ∑ a, ∑ b, g s j a b) = ∑ a, ∑ b, ∑ s, ∑ j, g s j a b := by
    simpa only [Fintype.sum_prod_type] using (Finset.sum_comm
      (s := (univ : Finset (S × Fin K))) (t := (univ : Finset (A × A)))
      (f := fun p q => g p.1 p.2 q.1 q.2))
  rw [swap]
  unfold TP at h
  simp only [← Finset.sum_mul, h, ite_mul, zero_mul, one_mul, sum_ite_eq,
    mem_univ, ↓reduceIte, marginal]

variable [Fintype E]

/-- For fixed Kraus and loss indices, recovery acts on logical labels by
a scalar. Diagonal tests kill off-diagonal entries. A difference of two
diagonal columns then has zero squared norm by the matrix-unit identities. -/
theorem scalar_entry (h : Recovers V W U) (r : Fin K) (s : S) (e : E)
    (j k : Fin K) :
    decode U (V (W k)) s j e = if j = k then decode U (V (W r)) s r e else 0 := by
  split
  next hj =>
    subst j
    let v := fun b t => decode U (V (W k)) b k t - decode U (V (W r)) b r t
    have hz : (∑ b, ∑ t, v b t * conj (v b t)) = 0 := by
      simp only [v, map_sub, sub_mul, mul_sub, sum_sub_distrib, h.2, ↓reduceIte, and_self]
      ring
    exact sub_eq_zero.mp (sum_squares_zero v hz s e)
  next hj =>
    apply sum_squares_zero (fun b t => decode U (V (W k)) b j t) _ s e
    simpa only [hj, and_self, ↓reduceIte] using h.2 k k j j

theorem recovery_common_proof [Fintype I] (h : Corrects V W) : ∃ G, Common V W G := by
  obtain ⟨_, S, inst, U, hu⟩ := h
  rcases isEmpty_or_nonempty (Fin K) with emp | ne
  · exact ⟨0,fun k => isEmptyElim k⟩
  obtain ⟨r⟩ := ne
  refine ⟨fun e f => ∑ s, decode U (V (W r)) s r e * conj (decode U (V (W r)) s r f), ?_⟩
  intro k l e f
  rw [← decode_pair hu.1]
  by_cases he : k = l
  · subst l
    simp [fun s e j => scalar_entry hu r s e j k, ite_mul]
  · simp [fun s e j => scalar_entry hu r s e j k, fun s e j =>
      scalar_entry hu r s e j l, ite_mul, he]

end ParticleLoss.Bound
