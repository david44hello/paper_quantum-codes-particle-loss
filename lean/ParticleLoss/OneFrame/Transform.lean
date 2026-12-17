/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneFrame.Scale
import Mathlib.Tactic

/-! # The degree-one coefficient on every layer -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneFrame
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.Degree
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem shift_term (i k : Fin q) (X : Endo q n) :
    unit n i k * X * (unit n i k)ᴴ =
      gen n i k * X * (gen n i k)ᴴ -
      if k = i then ((n:ℂ)/q) • (gen n i i * X + X * gen n i i) -
        ((n:ℂ)/q)^2 • X else 0 := by
  by_cases h : k = i
  · subst k
    have he : (gen n i i)ᴴ = gen n i i := by cases n <;> simp [gen]
    simp only [unit,↓reduceIte,conjTranspose_sub,conjTranspose_smul,he,conjTranspose_one,
      star_div₀,star_natCast,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub,smul_smul,sq]
    abel
  · simp only [unit,ite_eq_right h,ite_eq_right (Ne.symm h),sub_zero]

/-- The sandwich operator from the very same frame. -/
theorem shifted (hq : 2 ≤ q) (X : Endo q n) :
    phi X = (alpha q n : ℂ)⁻¹ • (composite q n X - ((n:ℂ)^2/q) • X) := by
  rw [phi,sandwich]
  simp only [shift_term,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    ← Finset.smul_sum,sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,total,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,sum_const,card_univ,
    Fintype.card_fin]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [← Nat.cast_smul_eq_nsmul ℂ,← add_smul,smul_smul,smul_smul,← sub_smul]
  congr 3
  field_simp
  ring

theorem eval (hq : 2 ≤ q) (hn : 1 ≤ n) (j : ℕ) :
    (alpha q n : ℂ)⁻¹ * ((value q n j:ℂ) - (n:ℂ)^2/q) = (W₁ q n j:ℂ) := by
  have hd := dim_pos (by omega : 1 ≤ q) n
  suffices he : (alpha q n)⁻¹ * (value q n j - (n:ℝ)^2/q) = W₁ q n j by
    simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_pow] using congrArg Complex.ofReal he
  unfold W₁ alpha value
  field_simp

/-- Its scalar on the nonzero jth layer equals the printed coefficient. -/
theorem coefficient (hq : 2 ≤ q) (hn : 1 ≤ n) (hj : j ≤ n) (X : Endo q n) :
    phi (part q n j X) = (W₁ q n j : ℂ) • part q n j X := by
  rw [shifted hq,eigen hq hj,← sub_smul,smul_smul,eval hq hn]

/-- The entire degree-one transform on arbitrary matrices. -/
theorem transform (hq : 2 ≤ q) (hn : 1 ≤ n) (X : Endo q n) :
    phi X = ∑ j ∈ range (n+1), (W₁ q n j : ℂ) • part q n j X := by
  have he : phi X = ∑ j ∈ range (n+1), phi (part q n j X) := by
    simp only [shifted hq,← Finset.smul_sum,sum_sub_distrib,← map_sum,complete]
  rw [he]
  exact sum_congr rfl fun j hj => coefficient hq hn (Nat.le_of_lt_succ (mem_range.mp hj)) X

end ParticleLoss.OneFrame
