/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourRates.Bounds
import Mathlib.Tactic

/-! # A seven-mode gap gives relative error at most seventeen divided by the mode count -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourRates
open Finset Nested Progression Rates FourDesigns ThreeRates
variable {q u K : ℕ}
theorem error (hu : 4 ≤ u) (huq : u ≤ q) (hgap : q-u ≤ 7)
    (lo : (u-1)*(u-2) ≤ 6*K) (hi : 6*K ≤ (q+1)*(q+2)) :
    |(K : ℝ) / leading q 4 1 - 1| ≤ 17 / (q : ℝ) := by
  have hq : 4 ≤ (q : ℝ) := by exact_mod_cast hu.trans huq
  have hp : 0 < (q : ℝ) := by linarith
  have hlo : ((u : ℝ)-1)*(u-2) ≤ 6*K := by
    have h : ((u-1 : ℕ) : ℝ)*((u-2 : ℕ) : ℝ) ≤ 6*(K : ℝ) := by exact_mod_cast lo
    rw [Nat.cast_sub (by omega : 1 ≤ u),Nat.cast_sub (by omega : 2 ≤ u)] at h
    norm_num at h
    exact h
  have hhi : 6*(K : ℝ) ≤ (q+1)*(q+2) := by exact_mod_cast hi
  have hd : (q : ℝ) ≤ u+7 := by exact_mod_cast (show q ≤ u+7 by omega)
  have hl : (u : ℝ) ≤ q := by exact_mod_cast huq
  have hmul := mul_le_mul_of_nonneg_right hd hp.le
  have he : leading q 4 1 = (q : ℝ)^2/6 := by
    norm_num [leading,Nat.factorial]
    ring
  rw [he,show (K : ℝ) / (q^2 / 6) - 1 = (6*K-q^2)/q^2 by field_simp,
    abs_div,abs_of_pos (pow_pos hp 2),div_le_div_iff₀ (pow_pos hp 2) hp]
  have bound : |6*(K : ℝ)-(q : ℝ)^2| ≤ 17*(q : ℝ) := by
    rw [abs_le]
    constructor
    · nlinarith only [hlo,hl,hmul,sq_nonneg ((q : ℝ)-u)]
    · nlinarith only [hhi,hq]
  exact (mul_le_mul_of_nonneg_right bound hp.le).trans_eq (by ring)

theorem window_proof (hu : 4 ≤ u) (huq : u ≤ q) (hgap : q-u ≤ 7)
    (hd : Ordinary u) : Estimate q := by
  intro kind
  obtain ⟨J,hJ,hp,lo,hi⟩ := envelope_proof hu huq hd kind
  refine ⟨J,hJ,hp,?_,error hu huq hgap lo hi⟩
  have hq : 0 < q := by omega
  norm_num [leading,Nat.factorial]
  positivity

theorem nearby_proof (hq : 4 ≤ q) :
    ∃ u, 4 ≤ u ∧ u ≤ q ∧ q-u ≤ 7 ∧ (u % 12 = 4 ∨ u % 12 = 8) := by
  let m := (q-4)/12
  by_cases h : 12*m+8 ≤ q
  · exact ⟨12*m+8,by omega,h,by unfold m; omega,.inr (by omega)⟩
  · exact ⟨12*m+4,by omega,by unfold m; omega,by omega,.inl (by omega)⟩

theorem from_family_proof (hu : 2 ≤ u) (hf : TriplingSeries.Family u) (g : ℕ) :
    let v := u*2^(g+1)
    ExactAt v 4 1 (v.choose 3 / v) ∧ ∀ r : ℕ, r ≤ 7 → Estimate (v+r) := by
  have hv : 4 ≤ u*2^(g+1) := by
    have hl : u ≤ u*2^g := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ,← mul_assoc]
    omega
  have hd := (hf.1 g).2.2.1
  exact ⟨ordinary_proof hv hd,fun r hr => window_proof hv (by omega) (by omega) hd⟩

theorem all_orders_proof (input : Families.QuadrupleInput) :
    (∀ q, q % 12 = 4 ∨ q % 12 = 8 → ExactAt q 4 1 (q.choose 3 / q)) ∧
    ∀ q, 4 ≤ q → Estimate q := by
  refine ⟨fun v hv => ordinary_proof (by omega) (input v hv),?_⟩
  intro v hv
  obtain ⟨w,hw,hwv,hgap,hr⟩ := nearby_proof hv
  exact window_proof hw hwv hgap (input w hr)

end ParticleLoss.FourRates
