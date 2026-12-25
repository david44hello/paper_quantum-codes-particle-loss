/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Alternating
import Mathlib.Tactic

/-! # Reconstructing an alternating occupation vector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SectorAction
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open ParticleLoss.Nested ParticleLoss.Power
open scoped ComplexConjugate ComplexOrder
variable {q n N t : ℕ} {X : Modes q}

abbrev Distinct (q n : ℕ) := {Y : Tuple q n // (List.ofFn Y).Nodup}

def labels (Y : Distinct q n) : Sector q n :=
  ⟨(List.ofFn Y.val).toFinset,(List.toFinset_card_of_nodup Y.property).trans List.length_ofFn⟩

def coeff (Y : Distinct q n) : ℂ :=
  scale n.factorial * orient true (List.ofFn Y.val)

theorem alt_at (v : Sector q n → ℂ) (Y : Distinct q n) :
    squareFree true v (List.ofFn Y.val) = coeff Y * v (labels Y) := by
  have hc : (List.ofFn Y.val).toFinset.card = n := (labels Y).property
  rw [squareFree, ite_eq_left Y.property, Ordered.extendSquare, dite_eq_left hc]
  rfl

theorem coeff_norm (Y : Distinct q n) :
    coeff Y * conj (coeff Y) = (n.factorial : ℂ)⁻¹ := by
  simp only [coeff,orient,ite_true, map_mul, conj_scale, map_pow, map_neg, map_one]
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one, scale_sq]

theorem labelled (X : Modes q) (v : Sector q n → ℂ) (Y Z : Distinct q n)
    (e : labels Y = labels Z) :
    transform X (squareFree true v) Y.val * conj (coeff Y) =
      transform X (squareFree true v) Z.val * conj (coeff Z) := by
  have hp : (List.ofFn Y.val).Perm (List.ofFn Z.val) := by
    apply (List.perm_ext_iff_of_nodup Y.property Z.property).mpr
    intro i
    have he : i ∈ (labels Y).val ↔ i ∈ (labels Z).val := by rw [e]
    simpa only [labels,List.mem_toFinset] using he
  obtain ⟨σ,hσ⟩ := permute Y.val Z.val hp
  have hc := cross_move X v (fun _ => 1) Z.val Z.val σ
  rw [← hσ, alt_at _ Y, alt_at _ Z, mul_one,mul_one] at hc
  exact hc

/-- Identical mode changes preserve the alternating sector. -/
theorem exterior_stable (X : Modes q) (n : ℕ) :
    Stable (squareFree (q := q) (N := n) true) n X := by
  intro v
  obtain ⟨g,hg⟩ := descend (labels (q := q) (n := n))
    (fun Y => transform X (squareFree true v) Y.val * conj (coeff Y)) (labelled X v)
  let w := fun B => (n.factorial : ℂ) * g B
  refine ⟨w,fun Y => ?_⟩
  change transform X (squareFree true v) Y = _
  by_cases h : (List.ofFn Y).Nodup
  · let Z : Distinct q n := ⟨Y,h⟩
    change transform X (squareFree true v) Z.val = squareFree true w (List.ofFn Z.val)
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [alt_at,show w (labels Z) = (n.factorial : ℂ) * g (labels Z) from rfl,hg]
    calc
      _ = (n.factorial : ℂ) * (coeff Z * conj (coeff Z)) *
          transform X (squareFree true v) Z.val := by rw [coeff_norm, mul_inv_cancel₀ hn,one_mul]
      _ = _ := by ring
  · rw [repeated X v Y h,squareFree,ite_eq_right h]

end ParticleLoss.SectorAction
