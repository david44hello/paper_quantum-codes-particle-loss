/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Compression.Channel
import Mathlib.Tactic

/-! # Spanning all products by traceless generators and the identity -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Compression
open Finset ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ} {I A E : Type}

theorem product_entry [Fintype A] (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ)
    (i j : E) (k l : Fin K) :
    product N V W i j k l = (N:ℂ) * marginal (V (W l)) (V (W k)) j i := by
  rw [product,marginal,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast,mul_comm (conj _)]

theorem products_iff [Fintype A] (hN : 1 ≤ N) (V : Split I A E) (W : Fin K → I → ℂ) :
    (∀ i j, Scalar (product N V W i j)) ↔ ∃ G, Common V W G := by
  constructor
  · intro h
    unfold Scalar at h
    choose z hz using h
    refine ⟨fun i j => z j i / (N:ℂ),?_⟩
    intro k l i j
    have nz : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    apply mul_left_cancel₀ nz
    rw [← product_entry,hz]
    by_cases e : k = l
    · subst l
      simp [mul_div_cancel₀ _ nz]
    · simp [e,Ne.symm e]
  · rintro ⟨G,h⟩ i j
    refine ⟨(N:ℂ)*G j i,fun k l => ?_⟩
    rw [product_entry,h]
    by_cases e : k = l <;> simp [e,eq_comm]

theorem compression_all [Fintype A] [Fintype E] (N : ℕ) (V : Split I A E)
    (W : Fin K → I → ℂ) (scalar : ∀ i j, Scalar (product N V W i j)) (H : E → E → ℂ) :
    Scalar (compression N V W H) := by
  unfold Scalar at scalar
  choose z hz using scalar
  refine ⟨∑ i, ∑ j, H i j * z i j,?_⟩
  intro k l
  by_cases eq : k = l <;> simp [compression,hz,eq]

theorem remove_trace [Fintype A] [Fintype E] [DecidableEq E]
    (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ) (H : E → E → ℂ)
    (identity : Scalar (compression N V W (fun i j => if i = j then 1 else 0)))
    (h : Generators N V W) (i : E) : Scalar (compression N V W H) := by
  let : Nonempty E := ⟨i⟩
  let a := (∑ j, H j j) / (Fintype.card E : ℂ)
  let D : E → E → ℂ := fun j k => if j = k then 1 else 0
  let T := fun j k => H j k - a * D j k
  have ht : (∑ j, T j j) = 0 := by
    have ne : (Fintype.card E : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [T,D,↓reduceIte,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [show (Fintype.card E:ℂ) * a = _ from mul_div_cancel₀ (∑ j, H j j) ne,sub_self]
  obtain ⟨b,hb⟩ := h T ht
  obtain ⟨c,hc⟩ := identity
  refine ⟨b+a*c,?_⟩
  intro k l
  have expand : compression N V W T k l =
      compression N V W H k l - a * compression N V W D k l := by
    simp only [compression,T,sub_mul,sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [hb, show compression N V W D k l = _ from hc k l] at expand
  rw [eq_sub_iff_add_eq] at expand
  rw [← expand]
  split <;> ring

theorem scalar_products [Fintype A] [Fintype E] [DecidableEq E]
    (N : ℕ) (V : Split I A E) (W : Fin K → I → ℂ)
    (identity : Scalar (compression N V W (fun i j => if i = j then 1 else 0))) :
    Generators N V W ↔ ∀ i j, Scalar (product N V W i j) := by
  constructor
  · intro h i j
    have e := remove_trace N V W (fun a b => if a = i ∧ b = j then 1 else 0) identity h i
    obtain ⟨z,hz⟩ := e
    refine ⟨z,?_⟩
    intro k l
    rw [← hz k l,compression, sum_eq_single i]
    · simp [ite_mul]
    · intro a _ ne
      simp [ne]
    · simp
  · intro h H _
    exact compression_all N V W h H

end ParticleLoss.Compression
