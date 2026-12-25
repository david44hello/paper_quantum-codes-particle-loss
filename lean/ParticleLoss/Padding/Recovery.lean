/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Padding.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Padding
open Finset Nested
open scoped ComplexConjugate

variable {q u m N t K : ℕ} {I I' A A' E E' : Type}

@[simp] theorem push_at (ι : I ↪ I') (x : I → ℂ) (i : I) : push ι x (ι i) = x i :=
  ι.injective.extend_apply x 0 i

theorem push_out (ι : I ↪ I') (x : I → ℂ) {i : I'} (h : i ∉ Set.range ι) :
    push ι x i = 0 := Function.extend_apply' (f := ι) x (0 : I' → ℂ) i h

theorem push_pair [Fintype I] [Fintype I'] (ι : I ↪ I') (x y : I → ℂ) :
    (∑ i, push ι x i * conj (push ι y i)) = ∑ j, x j * conj (y j) := by
  symm
  apply Fintype.sum_of_injective ι ι.injective
  · intro i hi
    rw [push_out _ _ hi, zero_mul]
  · intro j; rw [push_at, push_at]

variable {S : Type}

open scoped Classical in
/-- The old Kraus operators vanish off the embedded subspace. On the
orthogonal complement use one operator per label returning state j. -/
def extendRecovery (α : A ↪ A') (j : Fin K) (R : Recovery K A S) : Recovery K A' (S ⊕ A') :=
  fun s k a => match s with
  | .inl z => push α (R z k) a
  | .inr z => if k = j then if z = a then if a ∈ Set.range α then 0 else 1 else 0 else 0

theorem extend_tp [Fintype S] [Fintype A'] [DecidableEq A] [DecidableEq A']
    (α : A ↪ A') (j : Fin K) {R : Recovery K A S} (h : TP R) :
    TP (extendRecovery α j R) := by
  classical
  intro a b
  rw [Fintype.sum_sum_type]
  by_cases ha : a ∈ Set.range α
  · obtain ⟨a,rfl⟩ := ha
    by_cases hb : b ∈ Set.range α
    · obtain ⟨b,rfl⟩ := hb
      simp [extendRecovery, h a b, α.injective.eq_iff]
    · have he : α a ≠ b := fun he => hb ⟨a, he⟩
      simp [extendRecovery, push_out α _ hb, he]
  · by_cases he : a = b
    · subst b
      simp [extendRecovery, push_out α _ ha, ha, ite_mul]
    · simp [extendRecovery, push_out α _ ha, ha, he, ite_mul]

variable {V : Split I A E} {V' : Split I' A' E'}
variable {ι : I ↪ I'} {α : A ↪ A'} {ε : E ↪ E'}

theorem decode_old [Fintype A] [Fintype A'] (hc : Compatible ι α ε V V')
    (j : Fin K) (R : Recovery K A S) (v : I → ℂ) (s : S) (k : Fin K) :
    decode (extendRecovery α j R) (V' (push ι v)) (.inl s) k =
      push ε (decode R (V v) s k) := by
  funext e
  by_cases he : e ∈ Set.range ε
  · obtain ⟨e,rfl⟩ := he
    rw [push_at]
    unfold decode
    symm
    apply Fintype.sum_of_injective α α.injective
    · intro a ha
      simp [extendRecovery, push_out α _ ha]
    · intro a
      simp [extendRecovery, hc v]
  · rw [push_out _ _ he]
    apply sum_eq_zero
    intro a _
    by_cases ha : a ∈ Set.range α
    · obtain ⟨a,rfl⟩ := ha
      rw [hc v, push_at, push_out _ _ he, mul_zero]
    · simp [extendRecovery, push_out α _ ha]

theorem decode_extra [Fintype A'] (hc : Compatible ι α ε V V')
    (j : Fin K) (R : Recovery K A S) (v : I → ℂ) (s : A') (k : Fin K) (e : E') :
    decode (extendRecovery α j R) (V' (push ι v)) (.inr s) k e = 0 := by
  classical
  apply sum_eq_zero
  intro a _
  by_cases ha : a ∈ Set.range α
  · simp [extendRecovery, ha]
  · rw [hc v, push_out _ _ ha, mul_zero]

theorem transport_proof [Fintype I] [Fintype I'] [Fintype A] [Fintype A']
    [Fintype E] [Fintype E'] [DecidableEq A] [DecidableEq A']
    {V : Split I A E} {V' : Split I' A' E'} {W : Fin K → I → ℂ}
    {ι : I ↪ I'} {α : A ↪ A'} {ε : E ↪ E'} (hc : Compatible ι α ε V V')
    (hk : 0 < K) (h : Corrects V W) : Corrects V' (pushCode ι W) := by
  obtain ⟨ho, S, inst, R, ht, hr⟩ := h
  let j : Fin K := ⟨0,hk⟩
  refine ⟨?_, S ⊕ A', inferInstance, extendRecovery α j R, extend_tp α j ht, ?_⟩
  · intro k l
    unfold pushCode
    rw [push_pair, ho k l]
  · intro k l x y
    rw [Fintype.sum_sum_type]
    simp only [pushCode, decode_extra hc, zero_mul, sum_const_zero, add_zero,
      decode_old hc, push_pair, hr]

end ParticleLoss.Padding
