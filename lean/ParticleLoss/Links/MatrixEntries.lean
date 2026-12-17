/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Links.Classes
public import ParticleLoss.Equality.Support
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Links
open Finset Nested Progression Families Comparison Matrix
open scoped ComplexConjugate ComplexOrder
variable {q N t K : ℕ} {I A E S : Type}

/-- A common marginal really is a density matrix at positive dimension. -/
theorem density_proof [Fintype I] [Fintype A] [Fintype E]
    {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (hk : 0 < K) (hn : Bound.Normalized V) (ho : Orth W) (hc : Common V W G) :
    (Matrix.of G).PosSemidef ∧ Matrix.trace (Matrix.of G) = 1 := by
  let k : Fin K := ⟨0,hk⟩
  let X := (Matrix.of (V (W k)))ᵀ
  have he : Matrix.of G = X * Xᴴ := by
    ext e f
    simpa only [X, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, ← starRingEnd_apply, marginal, ↓reduceIte] using
      (hc k k e f).symm
  refine ⟨?_,Bound.common_trace hn ho hc hk⟩
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose X

/-- The joint reference and environment state is a product. -/
theorem reference_product_proof [Fintype A] {V : Split I A E}
    {W : Fin K → I → ℂ} {G : E → E → ℂ} (hc : Common V W G)
    (k l : Fin K) (e f : E) :
    reference V W k l e f = (if k = l then (K:ℂ)⁻¹ else 0) * G e f := by
  calc
    _ = (scale K * scale K) * marginal (V (W k)) (V (W l)) e f := by
      unfold reference marginal
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [map_mul, conj_scale]
      ring
    _ = _ := by rw [scale_sq, hc k l e f]; split <;> simp

theorem all_matrices_proof [Fintype A] [Fintype E] [Fintype S] [DecidableEq A]
    {V : Split I A E} {W : Fin K → I → ℂ} {R : Recovery K A S} (h : Recovers V W R)
    (ρ : Matrix (Fin K) (Fin K) ℂ) (x y : Fin K) :
    throughDecoder V W R ρ x y = ρ x y := by
  unfold throughDecoder
  simp_rw [h.2]
  simp [ite_and, mul_ite]

theorem nonnegative_image (hN : 1 ≤ N) {W : Fin K → Boson.Occ q N → ℂ}
    (hw : Equality.Nonnegative W) (k : Fin K) (i : Fin q) (Y : Boson.Occ q (N-1)) :
    ∃ x : ℝ, 0 ≤ x ∧ Equality.annihilate (W k) i Y = (x:ℂ) := by
  obtain ⟨x,hx,e⟩ := Equality.split_nonneg hN hw k Y (Equality.mode i)
  refine ⟨Real.sqrt N * x, by positivity, ?_⟩
  rw [Equality.annihilate, e, Complex.ofReal_mul]

/-- Nonnegative saturated loss images have disjoint supports. -/
theorem disjoint_images_proof (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Boson.Occ q N → ℂ}
    (h : Corrects (Boson.splitLoss q N 1) W) (eq : K*q = (q+N-2).choose (N-1))
    (hw : Equality.Nonnegative W) (k l : Fin K) (i j : Fin q) (ne : ¬ (i = j ∧ k = l))
    (Y : Boson.Occ q (N-1)) :
    Equality.annihilate (W k) i Y = 0 ∨ Equality.annihilate (W l) j Y = 0 := by
  let term := fun Z => (conj (Equality.annihilate (W k) i Z) *
    Equality.annihilate (W l) j Z).re
  have hn : 1 ≤ N := by omega
  have pos (Z : Boson.Occ q (N-1)) : 0 ≤ term Z := by
    obtain ⟨x,hx,ex⟩ := nonnegative_image hn hw k i Z
    obtain ⟨y,hy,ey⟩ := nonnegative_image hn hw l j Z
    simpa [term,ex,ey] using mul_nonneg hx hy
  have hsum : ∑ Z, term Z = 0 := by
    have e := Equality.annihilation_gram hq hN h eq k l i j
    rw [ite_eq_right ne] at e
    simpa only [term, Complex.re_sum, Complex.zero_re] using congrArg Complex.re e
  have zero := (sum_eq_zero_iff_of_nonneg fun Z _ => pos Z).mp hsum Y (mem_univ Y)
  obtain ⟨x,_,ex⟩ := nonnegative_image hn hw k i Y
  obtain ⟨y,_,ey⟩ := nonnegative_image hn hw l j Y
  have xy : x * y = 0 := by simpa [term,ex,ey] using zero
  simpa [ex,ey] using mul_eq_zero.mp xy

end ParticleLoss.Links
