/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Okada.Model
public import ParticleLoss.Compression.Statements
import Mathlib.Tactic

/-! # Vanishing traceless compressions force the uniform one-body state -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Okada
open Finset ParticleLoss.Boson ParticleLoss.Compression
open scoped ComplexConjugate
variable {q N K n m : ℕ}

theorem traceless_zero (hN : 1 ≤ N) {W : Fin K → Occ q N → ℂ} (ho : Orth W)
    (hc : ∃ G, Common (splitLoss q N 1) W G) (hz : TracelessOrthogonal W)
    (H : Occ q 1 → Occ q 1 → ℂ) (ht : (∑ i, H i i) = 0) :
    ∀ k l, compression N (splitLoss q N 1) W H k l = 0 := by
  intro k l
  obtain ⟨z,h⟩ := (symmetric_generators hN ho).mpr hc H ht
  have tr := hz H ht
  simp only [h,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tr
  have nz : (K:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have zero := (mul_eq_zero.mp tr).resolve_left nz
  simp [h,zero]

theorem uniform_of_traceless (hq : 1 ≤ q) (hN : 1 ≤ N) {W : Fin K → Occ q N → ℂ}
    (ho : Orth W) (hc : ∃ G, Common (splitLoss q N 1) W G) (hz : TracelessOrthogonal W) :
    Common (splitLoss q N 1) W (fun i j => if i = j then (q:ℂ)⁻¹ else 0) := by
  obtain ⟨G,h⟩ := hc
  intro k l i j
  rw [h k l i j]
  by_cases eq : k = l
  · subst l
    have hp : 0 < K := Nat.zero_lt_of_lt k.isLt
    have tr := Bound.common_trace (normalized_split (by omega : 1 ≤ N)) ho h hp
    change (∑ e, G e e) = 1 at tr
    let a : ℂ := if i = j then (q:ℂ)⁻¹ else 0
    let H := fun x y : Occ q 1 =>
      (if x = j ∧ y = i then (1:ℂ) else 0) - a * (if x = y then 1 else 0)
    have ne : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have ht : (∑ x, H x x) = 0 := by
      simp only [H,↓reduceIte,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul,
        card_univ,sector_card,Nat.add_sub_cancel,Nat.choose_one_right]
      by_cases e : i = j
      · subst j
        simp [a, mul_inv_cancel₀ ne]
      · have bad (x : Occ q 1) : ¬ (x = j ∧ x = i) := by grind
        simp [bad,a,e]
    have v := traceless_zero hN ho ⟨G,h⟩ hz H ht k k
    have red : compression N (splitLoss q N 1) W H k k =
        (N:ℂ)*G i j - a*(N:ℂ)*(∑ e, G e e) := by
      simp only [compression,H,sub_mul,sum_sub_distrib,product_entry,h k k,↓reduceIte]
      congr 1
      · rw [sum_eq_single j]
        · simp [ite_mul]
        · intro x _ hx
          simp [hx]
        · simp
      · simp [ite_mul, mul_ite, mul_assoc,Finset.mul_sum]
    rw [red,tr,mul_one,mul_comm a,← mul_sub] at v
    have nz : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have ans := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left nz)
    simpa only [↓reduceIte] using ans
  · simp [eq]

end ParticleLoss.Okada
