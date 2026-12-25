/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Polarization.Quadratic
public import ParticleLoss.SquareFree.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Polarization
open Finset Nested
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A]

omit [Fintype I] in
theorem state_quad {V : Split I A E} {W : Fin K → I → ℂ}
    (he : Expands V W) (x : Fin K → ℂ) (e f : E) :
    marginal (V (encode W x)) (V (encode W x)) e f =
      quad (fun k l => marginal (V (W k)) (V (W l)) e f) x := by
  have h : V (encode W x) = fun a t => ∑ k, x k * V (W k) a t :=
    funext fun a => funext fun t => he x a t
  rw [h]
  exact marginal_combination (fun k => V (W k)) x x e f

theorem same_iff_common_proof {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (ho : Orth W) (he : Expands V W) :
    SameMarginal V W G ↔ Common V W G := by
  constructor
  · intro h k l e f
    apply polarize (fun i j => marginal (V (W i)) (V (W j)) e f) (G e f) _ k l
    intro x hx
    rw [← state_quad he]
    exact h x ((encode_norm ho x).trans hx) e f
  · intro h x hx e f
    rw [encode_norm ho] at hx
    rw [state_quad he]
    unfold Common at h
    simp only [quad, h, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
      ← sum_mul, hx, one_mul]

theorem square_free_iff_proof (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    {G : Sector q t → Sector q t → ℂ} (ho : Orth W) :
    SameMarginal (splitLoss q N t fermion) W G ↔
      Common (splitLoss q N t fermion) W G := by
  exact same_iff_common_proof ho (fun x Y T => split_encode x W fermion Y T)

theorem boson_iff_proof {W : Fin K → Boson.Occ q N → ℂ}
    {G : Boson.Occ q t → Boson.Occ q t → ℂ} (ho : Orth W) :
    SameMarginal (Boson.splitLoss q N t) W G ↔
      Common (Boson.splitLoss q N t) W G := by
  apply same_iff_common_proof ho
  intro x Y T
  simp only [Boson.splitLoss, encode, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intros
  ring

theorem marginal_bound_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Sector q N → ℂ} {G : Sector q t → Sector q t → ℂ}
    (ho : Orth W) (h : SameMarginal (splitLoss q N t true) W G) :
    K * q.choose t ≤ q.choose (N-t) := by
  have hc := (square_free_iff_proof true ho).mp h
  have hf := SquareFree.further_split (q := q) hh true
  have hn := SquareFree.normalized_split (q := q) (by omega : t ≤ N) true
  simpa only [sector_card] using ParticleLoss.Bound.common_bound hn hf ho hc

end ParticleLoss.Polarization
