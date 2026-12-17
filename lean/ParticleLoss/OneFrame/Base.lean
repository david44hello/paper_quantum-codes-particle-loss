/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneFrame.Model
public import ParticleLoss.Degree.Statements
import Mathlib.Tactic

/-! # One particle and the traceless projection -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneFrame
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.Degree
open scoped ComplexConjugate
variable {q N n K j : ℕ}

open ParticleLoss.Equality

/-- Positive squared normalization of the generator frame. -/
theorem positive (hq : 2 ≤ q) (hn : 1 ≤ n) : 0 < alpha q n := by
  have hd := dim_pos (by omega : 1 ≤ q) n
  unfold alpha
  positivity

theorem dim_one (q : ℕ) : dimSym q 1 = q := by simp [dimSym]

theorem alpha_one (hq : 2 ≤ q) : alpha q 1 = 1 := by
  rw [alpha,dim_one]
  push_cast
  field_simp
  ring

theorem basic (i k : Fin q) :
    gen 1 i k = Matrix.single (mode i) (mode k) 1 := by
  have he (u : Fin q) : Sym.cons u (0 : Occ q 0) = mode u := by
    apply Sym.ext
    rw [Sym.coe_cons,mode_value]
    rfl
  have hv (u : Fin q) : amp u (0 : Occ q 0) = 1 := by simp [amp]
  ext Y Z
  rw [gen,Matrix.mul_apply,sum_eq_single (0 : Occ q 0)]
  · rw [conjTranspose_apply,ann,ann,of_apply,of_apply,he,he,hv,hv,Matrix.single_apply]
    split_ifs <;> simp_all
  · exact fun B _ h => (h (Subsingleton.elim B _)).elim
  · exact fun h => (h (mem_univ _)).elim

theorem tr_gen (i k : Fin q) : trace (gen 1 i k) = if i = k then 1 else 0 := by
  rw [basic]
  split
  · subst i; simp
  · exact trace_single_eq_of_ne _ _ _ ((mode_bijective q).1.ne (by assumption))

theorem first_part (hq : 2 ≤ q) (X : Endo q 1) :
    part q 1 1 X = X - (trace X / (q:ℂ)) • (1 : Endo q 1) := by
  rw [highest,sum_range_one,Layers.scalar hq,dim_one]

theorem first_unit (hq : 2 ≤ q) (i k : Fin q) :
    unit 1 i k = part q 1 1 (gen 1 i k) := by
  rw [first_part hq,tr_gen,unit]
  split <;> simp

theorem unit_lift (n : ℕ) (i k : Fin q) :
    raiseBoth q n (unit n i k) = (n:ℂ) • unit (n+1) i k := by
  rw [unit,unit,map_sub,lift_unit,smul_sub]
  split
  · rw [map_smul,lift_one,smul_smul,smul_smul,Nat.cast_succ]
    congr 2
    ring
  · rw [map_zero,smul_zero]

/-- A centered generator belongs to the first layer. -/
theorem member (hq : 2 ≤ q) (hn : 1 ≤ n) (i k : Fin q) :
    part q n 1 (unit n i k) = unit n i k := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [first_unit hq,mutually hq le_rfl le_rfl,ite_eq_left rfl]
  | succ n hn ih =>
    have he := projected_lift hq hn (unit n i k)
    rw [ih,unit_lift,map_smul] at he
    exact smul_right_injective _ (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℂ) ≠ 0) he

theorem first_zero (hq : 2 ≤ q) (X : Endo q 1) : trace (part q 1 1 X) = 0 := by
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [first_part hq,trace_sub,trace_smul,trace_one,sector_card,Nat.add_sub_cancel,
    Nat.choose_one_right,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

theorem entry (hq : 2 ≤ q) (X : Endo q 1) (i k : Fin q) :
    hs (unit 1 i k) X = part q 1 1 X (mode i) (mode k) := by
  have he : composite q 1 (unit 1 i k) = (value q 1 1 : ℂ) • unit 1 i k := by
    rw [first_unit hq]
    exact eigen hq le_rfl _
  rw [← Layers.pairing hq le_rfl X _ he,hs,unit,basic,conjTranspose_sub,Matrix.sub_mul,
    trace_sub,conjTranspose_single,star_one,trace_single_mul,smul_eq_mul,one_mul]
  split
  · rw [conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,trace_smul,
      first_zero hq,smul_zero,sub_zero]
  · simp

theorem rebuild (X : Endo q 1) :
    ∑ i, ∑ k, X (mode i) (mode k) • gen 1 i k = X := by
  ext Y Z
  obtain ⟨i,rfl⟩ := (mode_bijective q).2 Y
  obtain ⟨k,rfl⟩ := (mode_bijective q).2 Z
  simp [basic,Matrix.sum_apply,Matrix.single_apply,(mode_bijective q).1.eq_iff,ite_and]

theorem initial (hq : 2 ≤ q) (X : Endo q 1) : frame X = part q 1 1 X := by
  simp only [frame,entry hq]
  simp only [first_unit hq,← map_smul,← map_sum,rebuild]
  rw [mutually hq le_rfl le_rfl,ite_eq_left rfl]

end ParticleLoss.OneFrame
