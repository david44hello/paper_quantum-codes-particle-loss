/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourDesigns.Model
public import ParticleLoss.DoubleDesign.Statements
public import ParticleLoss.Ten.Statements
public import ParticleLoss.Affine.Statements
import Mathlib.Tactic

/-! # Iterations of the doubling construction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourDesigns
open Finset ParticleLoss.Families
variable {q : ℕ}

theorem add_pairs (hq : 2 ≤ q) (he : Even q) (d : Ordinary q) : Aug q := by
  obtain ⟨m,D,hd,hf⟩ := d
  obtain ⟨k,hk,hm⟩ := matching_resolution hq he
  exact ⟨_,_,add_matchings hd hf hk hm⟩

theorem bosons (hq : 2 ≤ q) (d : Aug q) : Optimal q 4 ((q+1)*(q+2)/6) := by
  obtain ⟨m,D,hd⟩ := d
  obtain ⟨h,he⟩ := quartic_code hq hd
  rw [← he,Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
  exact optimal_of_attains (by omega) (by decide) h

theorem realize (hq : 4 ≤ q) (he : Even q) (d : Ordinary q) : AllCodes q := by
  refine ⟨bosons (by omega) (add_pairs (by omega) he d),?_⟩
  obtain ⟨m,D,hd,hf⟩ := d
  obtain ⟨hr,hc⟩ := Affine.realization (N := 4) hq (by decide) hd hf
  change m*q = q.choose 3 at hc
  rw [← hc,Nat.mul_div_cancel _ (by omega : 0 < q)]
  exact ⟨D,hd,hf,hr⟩

theorem double (hq : 2 ≤ q) (he : Even q) (d : Aug q) : Ordinary (q+q) := by
  obtain ⟨m,D,hd⟩ := d
  exact DoubleDesign.doubling hq he hd

theorem even_scale (hq : 2 ≤ q) (he : Even q) (g : ℕ) :
    2 ≤ q*2^g ∧ Even (q*2^g) :=
  ⟨hq.trans (Nat.le_mul_of_pos_right _ (by positivity)),he.mul_right _⟩

theorem grow (hq : 2 ≤ q) (he : Even q) (d : Aug q) (g : ℕ) : Aug (q*2^g) := by
  induction g with
  | zero => simpa using d
  | succ g ih =>
    obtain ⟨hl,hm⟩ := even_scale hq he g
    rw [pow_succ,← mul_assoc,mul_two]
    exact add_pairs (by omega) ⟨_,rfl⟩ (double hl hm ih)

/-- Iterate from any augmented resolution. -/
theorem iterate (hq : 2 ≤ q) (he : Even q) (d : Aug q) (g : ℕ) :
    Aug (q*2^g) ∧ Optimal (q*2^g) 4 (((q*2^g)+1)*((q*2^g)+2)/6) ∧
    Ordinary (q*2^(g+1)) ∧ AllCodes (q*2^(g+1)) := by
  have ha := grow hq he d g
  obtain ⟨hl,hm⟩ := even_scale hq he g
  rw [pow_succ,← mul_assoc,mul_two]
  have hd := double hl hm ha
  exact ⟨ha,bosons hl ha,hd,realize (by omega) ⟨_,rfl⟩ hd⟩

/-- A family outside the pure powers of two. -/
theorem tens (g : ℕ) :
    Aug (10*2^g) ∧ Optimal (10*2^g) 4 (((10*2^g)+1)*((10*2^g)+2)/6) ∧
    Ordinary (10*2^(g+1)) ∧ AllCodes (10*2^(g+1)) := by
  exact iterate (by decide) (by decide) ⟨21,_,Ten.resolution⟩ g

end ParticleLoss.FourDesigns
