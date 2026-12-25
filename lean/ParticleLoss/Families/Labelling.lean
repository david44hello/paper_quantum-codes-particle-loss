/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Model
public import ParticleLoss.Equality.Annihilation
import Mathlib.Tactic

/-! # From regular occupation supports to a bijective survivor labelling -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- Each term has constant positive multiplicity on its support.
Each mode occurs exactly once per word, and each survivor can be extended. -/
structure Layout (N : ℕ) (P : Supports q K) : Prop where
  regular : ∀ k X, P k X → X.card = N ∧ ∀ i ∈ X, X.toFinset.card * X.count i = N
  unique : ∀ k i, ∃! X, P k X ∧ i ∈ X
  covers : ∀ Y : Occ q (N-1), ∃ k i, P k (Y.toMultiset + {i})

variable {P : Supports q K}

theorem specific_row (h : Layout N P) (k : Fin K) (T : Occ q 1) :
    ∃! Y : Occ q (N-1), P k (Y.toMultiset + T.toMultiset) := by
  obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
  obtain ⟨X,⟨hx,hi⟩,only⟩ := h.unique k i
  let Y : Occ q (N-1) := Sym.mk (X.erase i)
    (by rw [Multiset.card_erase_of_mem hi, (h.regular k X hx).1, Nat.pred_eq_sub_one])
  have e : Y.toMultiset + (mode i).toMultiset = X :=
    Multiset.add_singleton_eq_iff.mpr ⟨hi,rfl⟩
  refine ⟨Y, by simpa only [e] using hx, ?_⟩
  intro Z hz
  have eq := only (Z.toMultiset + (mode i).toMultiset)
    ⟨hz,by simp [mode_value]⟩
  exact Sym.ext (add_right_cancel (eq.trans e.symm))

theorem label_exists (hN : 1 ≤ N) (h : Layout N P)
    (count : K*q = (q+N-2).choose (N-1)) :
    ∃ e : Fin K × Occ q 1 ≃ Occ q (N-1),
      ∀ k (Y : Occ q (N-1)) (T : Occ q 1), P k (Y.toMultiset + T.toMultiset) ↔ Y = e (k,T) := by
  let f : Fin K × Occ q 1 → Occ q (N-1) :=
    fun p => (specific_row h p.1 p.2).choose
  have surj : Function.Surjective f := by
    intro Y
    obtain ⟨k,i,hy⟩ := h.covers Y
    exact ⟨(k,mode i),((specific_row h k (mode i)).choose_spec.2 Y hy).symm⟩
  have size : Fintype.card (Fin K × Occ q 1) = Fintype.card (Occ q (N-1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, sector_card q 1, Nat.add_sub_cancel,
      Nat.choose_one_right, sector_card, show q+(N-1)-1 = q+N-2 by omega, count]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,size⟩),?_⟩
  intro k Y T
  change _ ↔ Y = (specific_row h k T).choose
  exact ⟨(specific_row h k T).choose_spec.2 Y, fun e =>
    e.symm ▸ (specific_row h k T).choose_spec.1⟩

theorem split_entry (hN : 1 ≤ N) (h : Layout N P) (k : Fin K)
    (Y : Occ q (N-1)) (i : Fin q) (B : Occ q N)
    (hb : Y.toMultiset + {i} = B.toMultiset) (hit : P k B.toMultiset) :
    splitLoss q N 1 (word N P k) Y (mode i) = scale q := by
  have hm : i ∈ B.toMultiset := by rw [← hb]; simp
  have mult := (h.regular k _ hit).2 i hm
  have ht : (Real.sqrt (N:ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ ht
  rw [← annihilate, annihilate_entry _ _ _ B hb, word, ite_eq_left hit, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
    Nat.mul_comm, mult]

theorem label_split (hN : 1 ≤ N) (h : Layout N P)
    (e : Fin K × Occ q 1 ≃ Occ q (N-1))
    (spec : ∀ k (Y : Occ q (N-1)) (T : Occ q 1), P k (Y.toMultiset + T.toMultiset) ↔ Y = e (k,T))
    (k : Fin K) (Y : Occ q (N-1)) (T : Occ q 1) :
    splitLoss q N 1 (word N P k) Y T = if Y = e (k,T) then scale q else 0 := by
  obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
  let B := Boson.join (Nat.sub_add_cancel hN) Y (mode i)
  have hb : Y.toMultiset + (mode i).toMultiset = B.toMultiset := rfl
  split
  next eq => exact split_entry hN h k Y i B hb ((spec k Y (mode i)).mpr eq)
  next ne =>
    have miss : ¬ P k B.toMultiset := mt (spec k Y (mode i)).mp ne
    rw [split_coeff _ _ _ B hb, word, ite_eq_right miss, zero_mul]

end ParticleLoss.Families
