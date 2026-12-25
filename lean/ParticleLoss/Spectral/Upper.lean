/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Copies
public import ParticleLoss.Spectral.Peak
import Mathlib.Tactic

/-! # Domination at the largest eigenvalue -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

theorem copies_positive (K : ℕ) {M : Matrix E E ℂ} (h : M.PosSemidef) :
    (copies K M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (copies K M)ᴴ = _
    ext ⟨k,e⟩ ⟨l,f⟩
    simp only [conjTranspose_apply, copies, of_apply]
    by_cases he : k = l
    · subst l
      simpa using h.1.apply e f
    · simp [he, Ne.symm he]
  · intro x
    rw [dotProduct, Fintype.sum_prod_type]
    refine sum_nonneg fun k _ => ?_
    simp only [copies_apply, Pi.star_apply]
    exact h.dotProduct_mulVec_nonneg (fun e => x (k,e))

theorem copies_bound [DecidableEq E] {M : Matrix E E ℂ} (K : ℕ) (r : ℝ)
    (h : ((r : ℂ) • 1 - M).PosSemidef) :
    ((r : ℂ) • 1 - copies K Mᵀ).PosSemidef := by
  have heq : (r : ℂ) • 1 - copies K Mᵀ = copies K ((r : ℂ) • 1 - M)ᵀ := by
    ext ⟨k,e⟩ ⟨l,f⟩
    by_cases hk : k = l
    · subst l
      simp [copies, Matrix.one_apply, eq_comm]
    · simp [copies, Matrix.one_apply, hk]
  rw [heq]
  exact copies_positive K h.transpose

/-- The two positive summands below add up to r times the desired difference. -/
theorem shift_gram [DecidableEq A] [DecidableEq E] (X : Matrix A E ℂ)
    (r : ℝ) (hr : 0 < r) (h : ((r : ℂ) • 1 - Xᴴ * X).PosSemidef) :
    ((r : ℂ) • 1 - X * Xᴴ).PosSemidef := by
  let B := (r : ℂ) • 1 - X * Xᴴ
  have hh : Bᴴ = B := by simp [B]
  have hsq := posSemidef_self_mul_conjTranspose B
  rw [hh] at hsq
  have heq : B * B + X * ((r : ℂ) • 1 - Xᴴ * X) * Xᴴ = (r : ℂ) • B := by
    change ((r : ℂ) • 1 - X * Xᴴ) * B + _ = _
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_add_eq_add_sub]
    have he : X * ((r : ℂ) • 1 - Xᴴ * X) * Xᴴ = X * Xᴴ * B := by
      simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [he, add_sub_cancel_right]
  have hsum := hsq.add (h.mul_mul_conjTranspose_same X)
  rw [heq] at hsum
  have hpos : 0 ≤ (r : ℂ)⁻¹ := by rw [← Complex.ofReal_inv,Complex.zero_le_real]; positivity
  simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')] using hsum.smul hpos

/-- The operator bound for the normalized surviving state at the largest
eigenvalue of the marginal. -/
theorem upper [DecidableEq A] [DecidableEq E] (hc : Common V W G) (hp : 0 < K)
    (r : ℝ) (hr : Highest (Matrix.of G) r) :
    (((r : ℂ) / K) • (1 : Matrix A A ℂ) - rho V W).PosSemidef := by
  have h : ((r : ℂ) • 1 - (columns V W)ᴴ * columns V W).PosSemidef := by
    rw [(gram hc).2]
    exact copies_bound K r hr.2.2
  have hb := shift_gram (columns V W) r hr.1 h
  rw [(gram hc).1] at hb
  have hp' : 0 < (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr (by exact_mod_cast hp)
  have hu := hb.smul hp'.le
  rw [smul_sub, smul_smul, mul_comm, ← div_eq_mul_inv] at hu
  exact hu

/-- The largest survivor eigenvalue is r/K and has multiplicity mK. -/
theorem highest_survivor [DecidableEq A] [DecidableEq E] (hc : Common V W G)
    (hp : 0 < K) (r : ℝ) (hr : Highest (Matrix.of G) r) :
    Highest (rho V W) (r / K) ∧
    mult (rho V W) ((r : ℂ) / K) = mult (Matrix.of G) r * K := by
  have hm := (nonzero_spectrum hc hp r (Complex.ofReal_ne_zero.mpr hr.1.ne')).2
  refine ⟨⟨by have := hr.1; positivity, ?_, ?_⟩, hm⟩
  · rw [Complex.ofReal_div, Complex.ofReal_natCast, hm]
    exact Nat.mul_pos hr.2.1 hp
  · rw [Complex.ofReal_div, Complex.ofReal_natCast]
    exact upper hc hp r hr

end ParticleLoss.Spectral
