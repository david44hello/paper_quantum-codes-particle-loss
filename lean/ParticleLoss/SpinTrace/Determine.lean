/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinTrace.Coherent
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Recovering every entry from coherent tests -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinTrace
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Input
open ParticleLoss.Entropy ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation
open scoped ComplexConjugate
variable {n : ℕ} {U : Power.Modes 2}

/-- The two arguments will first be a complex number and its conjugate. -/
def form (X : Op n) (s t : ℂ) : ℂ :=
  ∑ Y, (∑ Z, (root n (index Y) * root n (index Z) * X Y Z) * s^index Z) * t^index Y

theorem diagonal_test (X : Op n) (z : ℂ) :
    test X z 1 = form X z (conj z) := by
  simp only [test,ket,physical_entry,Printed.coherent,mulVec,dotProduct,form,Pi.star_apply,
    one_pow,mul_one,← starRingEnd_apply,map_mul,map_pow,root_real,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => ?_
  ring

/-- Continue a polynomial from the real axis using infinitely many roots. -/
theorem continue_real (p : Polynomial ℂ) (h : ∀ x : ℝ, p.eval (x : ℂ) = 0) (z : ℂ) :
    p.eval z = 0 := by
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨x,rfl⟩
    exact (h x).trans Polynomial.eval_zero.symm
  rw [hp,Polynomial.eval_zero]

theorem continue_form (X : Op n) (s t : Polynomial ℂ)
    (h : ∀ x : ℝ, form X (s.eval x) (t.eval x) = 0) (z : ℂ) :
    form X (s.eval z) (t.eval z) = 0 := by
  let P : Polynomial ℂ := ∑ Y, (∑ Z, Polynomial.C
    (root n (index Y) * root n (index Z) * X Y Z) * s^index Z) * t^index Y
  have he (v : ℂ) : P.eval v = form X (s.eval v) (t.eval v) := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,form]
  rw [← he]
  exact continue_real P (fun x => (he x).trans (h x)) z

theorem along (X : Op n) (f g : ℂ → ℂ) (p q : Polynomial ℂ)
    (hp : ∀ z : ℂ, p.eval z = f z) (hq : ∀ z : ℂ, q.eval z = g z)
    (h : ∀ r : ℝ, form X (f r) (g r) = 0) (z : ℂ) : form X (f z) (g z) = 0 := by
  rw [← hp,← hq]
  apply continue_form
  intro r
  rw [hp,hq,h]

/-- Continue in the real part, then in the imaginary part. The complex
change of variables is invertible. -/
theorem separate (X : Op n) (h : ∀ z : ℂ, form X z (conj z) = 0) (s t : ℂ) :
    form X s t = 0 := by
  have h₁ (x : ℂ) (y : ℝ) : form X (x+y*Complex.I) (x-y*Complex.I) = 0 := by
    have he (r : ℝ) : form X ((r:ℂ)+y*Complex.I) ((r:ℂ)-y*Complex.I) = 0 := by
      simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg]
        using h (r+y*Complex.I)
    refine along X (fun z => z+y*Complex.I) (fun z => z-y*Complex.I)
      (Polynomial.X + Polynomial.C (y*Complex.I))
      (Polynomial.X - Polynomial.C (y*Complex.I)) ?_ ?_ he x
    · intro z; rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    · intro z; rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have h₂ (x y : ℂ) : form X (x+y*Complex.I) (x-y*Complex.I) = 0 := by
    refine along X (fun z => x+z*Complex.I) (fun z => x-z*Complex.I)
      (Polynomial.C x + Polynomial.X * Polynomial.C Complex.I)
      (Polynomial.C x - Polynomial.X * Polynomial.C Complex.I) ?_ ?_ (h₁ x) y
    · intro z; rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C]
    · intro z; rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C]
  have he := h₂ ((s+t)/2) (((s-t)/2)/Complex.I)
  rwa [div_mul_cancel₀ _ Complex.I_ne_zero,show (s+t)/2+(s-t)/2=s by ring,
    show (s+t)/2-(s-t)/2=t by ring] at he

theorem extract (c : H n) (h : ∀ z : ℂ, (∑ Y, c Y * z^index Y) = 0) (B : Occ 2 n) :
    c B = 0 := by
  have hp : (∑ Y, Polynomial.C (c Y) * Polynomial.X ^ index Y) = 0 := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,h]
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (index B)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,
    index_inj.eq_iff, sum_ite_eq,mem_univ,↓reduceIte] at hc
  exact hc

/-- Unit coherent states determine all matrix entries. -/
theorem determined (X : Op n)
    (h : ∀ z w : ℂ, conj z * z + conj w * w = 1 → test X z w = 0) : X = 0 := by
  have hh (s t : ℂ) := separate X (fun z => (diagonal_test X z).symm.trans (unrestricted X h z)) s t
  ext Y Z
  have hr (s : ℂ) := extract (fun B => ∑ D, (root n (index B) * root n (index D) * X B D) *
      s^index D) (hh s) Y
  have he := extract (fun D => root n (index Y) * root n (index D) * X Y D) hr Z
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (root_ne (index_le Y)) (root_ne (index_le Z)))

/-- The physical adjoint is injective. -/
theorem injective (n : ℕ) : Function.Injective (up n) := by
  intro X Y h
  apply sub_eq_zero.mp
  apply determined
  intro z w hw
  have he : up n (X-Y) = 0 := by
    rw [show up n (X-Y) = up n X - up n Y by
      simp only [up, Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib],h,sub_self]
  rw [← unit_test _ _ _ hw,he]
  simp [test]

end ParticleLoss.SpinTrace
