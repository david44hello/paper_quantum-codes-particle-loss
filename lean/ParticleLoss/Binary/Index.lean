/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Binary.Model
public import ParticleLoss.TwoMode.Pair
import Mathlib.Tactic

/-! # The occupation count and binomial normalization -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Binary
open Finset Matrix ParticleLoss.TwoMode ParticleLoss.Boson ParticleLoss.Raw
open ParticleLoss.Tensor ParticleLoss.SectorAction
open scoped ComplexConjugate
variable {n m t N K : ℕ}

theorem index_le (B : Occ 2 n) : index B ≤ n := Nat.le_of_lt_succ (countIndex B).isLt
theorem other (B : Occ 2 n) : B.toMultiset.count 0 + index B = n := by
  have hb := count_sum B
  rw [Fin.sum_univ_two] at hb
  exact hb

theorem index_inj : Function.Injective (index (n := n)) := by
  intro Y Z h
  apply Sym.ext
  apply Multiset.ext.mpr
  intro i
  fin_cases i
  · have a := other Y
    have b := other Z
    change Y.toMultiset.count 0 = Z.toMultiset.count 0
    omega
  · exact h

/-- An occupation is uniquely determined by its count of mode 1. -/
theorem count_bijective (n : ℕ) : Function.Bijective (countIndex (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro Y Z h
    exact index_inj (congrArg Fin.val h)
  · rw [sector_card,Fintype.card_fin,show 2+n-1 = n+1 by omega, Nat.choose_succ_self_right]

def coord (n : ℕ) : Occ 2 n ≃ Fin (n+1) :=
  Equiv.ofBijective _ (count_bijective n)

theorem index_bit (b : Bool) : index (bit b) = b.toNat := by
  cases b <;> decide +kernel

/-- The Boolean label exactly parametrizes the one-particle sector. -/
theorem bit_bijective : Function.Bijective bit := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro a b h
    have e := congrArg index h
    rw [index_bit,index_bit] at e
    cases a <;> cases b <;> simp_all
  · simp [sector_card]

def bits : Bool ≃ Occ 2 1 := Equiv.ofBijective bit bit_bijective

theorem root_ne {i : ℕ} (hi : i ≤ n) : root n i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hi)).ne'

theorem root_sq (n i : ℕ) : root n i * root n i = weight n i := by
  rw [root,← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rfl

@[simp] theorem root_real (n i : ℕ) : conj (root n i) = root n i := Complex.conj_ofReal _

/-- Every physical vector has a raw representative supported in degrees 0 to n. -/
theorem represent (v : H n) : ∃ x : Word, (∀ i, n < i → x i = 0) ∧ physical n x = v := by
  let f : Word := fun i => if h : i < n+1 then
      v ((coord n).symm ⟨i,h⟩) / root n i else 0
  refine ⟨f,fun i hi => dite_eq_right (by omega : ¬i < n+1), ?_⟩
  funext B
  have hb : index B < n+1 := (countIndex B).isLt
  change root n (index B) * f (index B) = _
  rw [show f (index B) = v ((coord n).symm (coord n B)) / root n (index B) from dite_eq_left hb,
    Equiv.symm_apply_apply,mul_div_cancel₀ _ (root_ne (index_le B))]

theorem sum_index (n : ℕ) (f : ℕ → ℂ) :
    ∑ B : Occ 2 n, f (index B) = ∑ i ∈ range (n+1), f i :=
  (Equiv.sum_comp (coord n) (fun i => f i.val)).trans (Fin.sum_univ_eq_sum_range f _)

theorem physical_entry (x : Word) (B : Occ 2 n) :
    physical n x B = root n (index B) * x (index B) := rfl

/-- Raw and physical inner products agree. -/
theorem pairing (n : ℕ) (x y : Word) :
    (∑ B, physical n x B * conj (physical n y B)) = TwoMode.pair n x y := by
  rw [TwoMode.pair, ← sum_index]
  refine sum_congr rfl fun B _ => ?_
  rw [physical_entry, physical_entry,map_mul,root_real,mul_mul_mul_comm, root_sq,mul_assoc]

/-- Orthogonality matches on the exact finite supports. -/
theorem orthogonal (C : Encoder K) (h : ∀ k i, n < i → C k i = 0) :
    TwoMode.Orthonormal n C ↔ Orth (fun k => physical n (C k)) := by
  simp only [TwoMode.Orthonormal, Orth,pairing]
  exact ⟨And.right,fun h' => ⟨h,h'⟩⟩

end ParticleLoss.Binary
