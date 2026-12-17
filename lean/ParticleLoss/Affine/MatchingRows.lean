/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.MatchingSupport
import Mathlib.Tactic

/-! # An injective loss labelling for the matching words -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

open Boson Equality
variable {M : Blocks q K}

theorem unique_match_row (m : Uniform M 2 2) (f : Full M)
    (k : Fin (K+1)) (T : Occ q 1) :
    ∃! Y : Occ q 3, quartic M k (Y.toMultiset + T.toMultiset) := by
  obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
  obtain ⟨X,⟨hx,hi⟩,only⟩ := matching_unique m f k i
  let Y : Occ q 3 := Sym.mk (X.erase i)
    (by rw [Multiset.card_erase_of_mem hi, (matching_term m hx).1.1]; decide)
  have e : Y.toMultiset + (mode i).toMultiset = X :=
    Multiset.add_singleton_eq_iff.mpr ⟨hi,rfl⟩
  refine ⟨Y, by simpa only [e] using hx, ?_⟩
  intro Z hz
  have eq := only (Z.toMultiset + (mode i).toMultiset) ⟨hz,by simp [mode_value]⟩
  exact Sym.ext (add_right_cancel (eq.trans e.symm))

theorem match_labels (m : Uniform M 2 2) (f : Full M) :
    ∃ e : Fin (K+1) × Occ q 1 ↪ Occ q 3,
      ∀ k (Y : Occ q 3) (T : Occ q 1), quartic M k (Y.toMultiset + T.toMultiset) ↔
        Y = e (k,T) := by
  let lab := fun p : Fin (K+1) × Occ q 1 => (unique_match_row m f p.1 p.2).choose
  have inj : Function.Injective lab := by
    rintro ⟨k,T⟩ ⟨l,S⟩ e
    have ht := (unique_match_row m f k T).choose_spec.1
    have hs := (unique_match_row m f l S).choose_spec.1
    change (unique_match_row m f k T).choose = (unique_match_row m f l S).choose at e
    rw [e] at ht
    exact matching_injective m ht hs
  refine ⟨⟨lab,inj⟩,?_⟩
  intro k Y T
  change _ ↔ Y = (unique_match_row m f k T).choose
  exact ⟨(unique_match_row m f k T).choose_spec.2 Y, fun eq =>
    eq.symm ▸ (unique_match_row m f k T).choose_spec.1⟩

theorem matching_split (m : Uniform M 2 2) (f : Full M) :
    ∃ e : Fin (K+1) × Occ q 1 ↪ Occ q 3,
      ∀ k Y T, Boson.splitLoss q 4 1 (Families.word 4 (quartic M) k) Y T =
        if Y = e (k,T) then scale q else 0 := by
  obtain ⟨e,spec⟩ := match_labels m f
  refine ⟨e,?_⟩
  intro k Y T
  obtain ⟨i,rfl⟩ := (mode_bijective q).surjective T
  let B := Boson.join (show 3+1 = 4 from rfl) Y (mode i)
  have hb : Y.toMultiset + (mode i).toMultiset = B.toMultiset := rfl
  split
  next eq =>
    have hit : quartic M k B.toMultiset := (spec k Y (mode i)).mpr eq
    have hm : i ∈ B.toMultiset := by rw [← hb]; simp [mode_value]
    have mult := (matching_term m hit).1.2 i hm
    have ht : (Real.sqrt (4:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ ht
    change annihilate (Families.word 4 (quartic M) k) i Y = _
    rw [annihilate_entry _ _ _ B hb, Families.word, ite_eq_left hit, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
      Nat.mul_comm, mult, Nat.cast_ofNat]
  next ne =>
    have miss : ¬ quartic M k B.toMultiset := mt (spec k Y (mode i)).mp ne
    rw [split_coeff _ _ _ B hb, Families.word, ite_eq_right miss, zero_mul]

end ParticleLoss.Affine
