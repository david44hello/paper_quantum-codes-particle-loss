/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Endpoints.Model
public import ParticleLoss.Rates.Statements
import Mathlib.Tactic

/-! # Both sector ratios at the original mode count

Cancel the common factorials exactly before estimating. What remains
is a product of N−2t factors, each within the same fixed distance of q.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Endpoints
open Rates Progression
variable {q u N t : ℕ}

/-- A polynomial identity at every natural argument, including q < r. -/
theorem binomial_proof (r : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree = r ∧ P.leadingCoeff = (r.factorial : ℝ)⁻¹ ∧
      ∀ q : ℕ, P.eval (q : ℝ) = (q.choose r : ℝ) := by
  have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  refine ⟨Polynomial.C (r.factorial : ℝ)⁻¹ * descPochhammer ℝ r, ?_,
    (monic_descPochhammer ℝ r).leadingCoeff_C_mul _, ?_⟩
  · rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hf)),
      descPochhammer_natDegree]
  · intro q
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ hf]

/-- Leaving fewer than a period of modes vacant selects the largest
admissible integer, even when q itself is admissible. -/
theorem largest_proof (hq : N ≤ q) :
    ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N ∧
      ∀ v, v ≤ q → Nat.ModEq (modulus N) v N → v ≤ u := by
  obtain ⟨_,u,hu,hq',gap,hmod⟩ := nearby N q hq
  refine ⟨u,hu,hq',gap,hmod,?_⟩
  intro v hv he
  exact (he.trans hmod.symm).le_of_lt_add (by omega)

theorem product_bounds (ht : 1 ≤ t) (hh : 2*t < N) (huq : u ≤ q)
    (gap : q-u < modulus N) (kind : Kind) :
    ∃ x : ℕ, t.factorial * x * dim u t kind = (N-t).factorial * dim u (N-t) kind ∧
      (q-shift N)^(N-2*t) ≤ x ∧ x ≤ (q+shift N)^(N-2*t) := by
  have fall : (q-shift N)^(N-2*t) ≤ (u-t).descFactorial (N-2*t) ∧
      (u-t).descFactorial (N-2*t) ≤ (q+shift N)^(N-2*t) := by
    constructor
    · exact (Nat.pow_le_pow_left (by unfold shift; omega) _).trans
        (Nat.pow_sub_le_descFactorial _ _)
    · exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  cases kind with
  | fermion | hardCore => exact ⟨_, falling_ratio u hh, fall⟩
  | boson =>
    refine ⟨_, rising_ratio u hh, ?_, ?_⟩
    · exact (Nat.pow_le_pow_left (by unfold shift; omega) _).trans
        (Nat.pow_succ_le_ascFactorial _ _)
    · have h := Nat.ascFactorial_le_pow_add (u+t-1) (N-2*t)
      rw [show u+t-1+1 = u+t by omega] at h
      exact h.trans (Nat.pow_le_pow_left (by unfold shift; omega) _)

/-- The same relative error bound holds for the sector ratio itself at
any nearby size, with its leading term still evaluated at q. -/
theorem ratio_error_proof (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q)
    (hu : N ≤ u) (huq : u ≤ q) (gap : q-u < modulus N) (kind : Kind) :
    0 < dim u t kind ∧ 0 < leading q N t ∧
      |ratio u N t kind / leading q N t - 1| ≤ errorConstant N t / q := by
  have hd : 0 < dim u t kind := by cases kind <;> apply Nat.choose_pos <;> omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ha : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hb : 0 < ((N-t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (N-t)
  have hc : 0 < (dim u t kind : ℝ) := by exact_mod_cast hd
  refine ⟨hd,by unfold leading; positivity,?_⟩
  obtain ⟨x,hx,lo,hi⟩ := product_bounds ht hh huq gap kind
  have hrat : ratio u N t kind / leading q N t = (x : ℝ) / (q : ℝ)^(N-2*t) := by
    have he : (t.factorial : ℝ) * x * dim u t kind =
        ((N-t).factorial : ℝ) * dim u (N-t) kind := by exact_mod_cast hx
    unfold ratio leading
    field_simp
    linarith only [he]
  rw [hrat]
  apply relative_error hq' (Nat.cast_nonneg (shift N)) (by exact_mod_cast hq)
  · rw [← Nat.cast_sub hq]
    exact_mod_cast lo
  · exact_mod_cast hi

/-- The lower ratio at the largest progression point and all three upper
ratios have matching leading term, with no existence input for this estimate. -/
theorem endpoints_proof (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q) :
    ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N ∧
      (∀ v, v ≤ q → Nat.ModEq (modulus N) v N → v ≤ u) ∧
      0 < u.choose t ∧ 0 < leading q N t ∧
      |((u.choose (N-t) : ℝ) / u.choose t) / leading q N t - 1| ≤ errorConstant N t / q ∧
      ∀ kind, 0 < dim q t kind ∧
        |ratio q N t kind / leading q N t - 1| ≤ errorConstant N t / q := by
  have hN : N ≤ q := by unfold shift at hq; omega
  obtain ⟨u,hu,huq,gap,hm,top⟩ := largest_proof hN
  obtain ⟨hd,hp,lo⟩ := ratio_error_proof ht hh hq hu huq gap .fermion
  refine ⟨u,hu,huq,gap,hm,top,hd,hp,lo,?_⟩
  intro kind
  have g : q-q < modulus N := by rw [Nat.sub_self]; exact (nearby N q hN).1
  obtain ⟨h,_,hi⟩ := ratio_error_proof ht hh hq hN le_rfl g kind
  exact ⟨h,hi⟩

end ParticleLoss.Endpoints
