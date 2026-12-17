/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Occupation.Model
import Mathlib.Tactic

/-! # Normalization of the coordinate number operator -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Occupation
open Finset Matrix ParticleLoss.Boson ParticleLoss.Number
open scoped ComplexConjugate ComplexOrder
variable {q n : ℕ}

theorem singleton_weight (M : Multiset (Fin q)) (i : Fin q) :
    ways M (Sym.oneEquiv i).toMultiset = M.count i := by
  have hb : ways M 0 = 1 := by simp [ways]
  change ways M (i ::ₘ 0) = _
  simpa [hb] using ways_out M 0 i

theorem coordinate_entry (T : Occ q 1) (Y : Occ q (n+1)) (Z : Occ q n) :
    lifted (cut q (n+1) 1 n) (Pi.single T 1) Y Z =
      conj (cut q (n+1) 1 n Z T Y) := by
  simp [lifted, mulVec_single_one]

theorem one_hit (x : Sector q (n+1)) (Y : Occ q (n+1)) (Z : Occ q n) (i : Fin q)
    (h : Z.toMultiset + (Sym.oneEquiv i).toMultiset = Y.toMultiset) :
    conj (cut q (n+1) 1 n Z (Sym.oneEquiv i) Y) *
      (∑ B, cut q (n+1) 1 n Z (Sym.oneEquiv i) B * x B) =
      (Y.toMultiset.count i : ℂ) * ((n+1 : ℕ) : ℂ)⁻¹ * x Y := by
  have hc := cut_hit h
  have he : ways Y.toMultiset Z.toMultiset = Y.toMultiset.count i := by
    rw [← singleton_weight, ← h, ways_symm]
  rw [he, Nat.choose_one_right] at hc
  rw [cut_apply _ _ _ Y h, ← hc]
  simp only [cut, of_apply, ite_eq_left h]
  ring

theorem hit_iff (Y : Occ q (n+1)) (Z : Occ q n) (i : Fin q) :
    Z.toMultiset + (Sym.oneEquiv i).toMultiset = Y.toMultiset ↔ Sym.cons i Z = Y := by
  rw [← Sym.coe_inj, Sym.coe_cons]
  change Z.toMultiset + {i} = Y.toMultiset ↔ _
  rw [add_comm, Multiset.singleton_add]

/-- On a coordinate mode the observable counts its particles exactly. -/
theorem coordinate (i : Fin q) (x : Sector q (n+1)) (Y : Occ q (n+1)) :
    (number (n+1) (cut q (n+1) 1 n) (Pi.single (Sym.oneEquiv i) 1) *ᵥ x) Y =
      (Y.toMultiset.count i : ℂ) * x Y := by
  rw [number, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, coordinate_entry, conjTranspose_apply, ← starRingEnd_apply,
    starRingEnd_self_apply]
  by_cases h : i ∈ Y
  · rw [sum_eq_single (Y.erase i h)]
    · rw [one_hit x Y _ i ((hit_iff Y _ i).mpr (Sym.cons_erase h))]
      have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      field_simp
    · intro Z _ hz
      have hm := (hit_iff Y Z i).not.mpr fun e =>
        hz ((Sym.cons_inj_right i _ _).mp (e.trans (Sym.cons_erase h).symm))
      rw [cut_miss hm, map_zero, zero_mul]
    · simp
  · have hc : Y.toMultiset.count i = 0 := Multiset.count_eq_zero_of_notMem h
    rw [hc, Nat.cast_zero, zero_mul, sum_eq_zero, mul_zero]
    intro Z _
    have hm := (hit_iff Y Z i).not.mpr fun e => h (e ▸ Sym.mem_cons_self i Z)
    rw [cut_miss hm, map_zero, zero_mul]

end ParticleLoss.Occupation
