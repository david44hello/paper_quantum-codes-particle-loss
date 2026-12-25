/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ladder.Model
public import ParticleLoss.Okada.Statements
import Mathlib.Tactic

/-! # Canonical commutation in occupation coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ladder
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada
open scoped ComplexConjugate
variable {q N n K j : ℕ}

@[simp] theorem amp_star (i : Fin q) (Y : Occ q n) : star (amp i Y) = amp i Y :=
  Complex.conj_ofReal _

theorem amp_sq (i : Fin q) (Y : Occ q n) :
    amp i Y * amp i Y = (Y.toMultiset.count i : ℂ) + 1 := by
  rw [amp,← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

theorem amp_cons (i k : Fin q) (Y : Occ q n) (h : i ≠ k) :
    amp i (Sym.cons k Y) = amp i Y := by
  rw [amp,Sym.coe_cons,Multiset.count_cons_of_ne h]
  rfl

theorem row (i : Fin q) (Y : Occ q n) (f : Occ q (n+1) → ℂ) :
    (∑ B, ann n i Y B * f B) = amp i Y * f (Sym.cons i Y) := by
  simp [ann,ite_mul]

/-- Coordinate matrix for the physical, unnormalized annihilation. -/
theorem physical (v : Occ q (n+1) → ℂ) (i : Fin q) :
    ann n i *ᵥ v = Equality.annihilate v i := by
  funext Y
  have hh : Y.toMultiset + {i} = (Sym.cons i Y).toMultiset := by
    rw [Sym.coe_cons,add_comm,Multiset.singleton_add]
  rw [mulVec,dotProduct,row,Equality.annihilate_entry _ _ _ _ hh,Sym.coe_cons,
    Multiset.count_cons_self]
  rfl

theorem created (i k : Fin q) (Y : Occ q n) (Z : Occ q (n+1)) :
    gen (n+1) k i (Sym.cons k Y) Z = amp k Y * ann n i Y Z := by
  rw [gen,Matrix.mul_apply,sum_eq_single Y]
  · simp [conjTranspose_apply,ann]
  · intro B _ hb
    rw [conjTranspose_apply,ann,of_apply,ite_eq_right (mt (Sym.cons_inj_right _ _ _).mp hb),
      star_zero,zero_mul]
  · simp

theorem missing (i k : Fin q) (Y Z : Occ q (n+1)) (h : k ∉ Y) :
    gen (n+1) k i Y Z = 0 := by
  rw [gen,Matrix.mul_apply]
  refine sum_eq_zero fun B _ => ?_
  have ha : Sym.cons k B ≠ Y := fun e => h (e ▸ Sym.mem_cons_self k B)
  rw [conjTranspose_apply,ann,of_apply,ite_eq_right ha,star_zero,zero_mul]

theorem diag (i : Fin q) (Y Z : Occ q n) :
    gen n i i Y Z = (Y.toMultiset.count i : ℂ) * (1 : Endo q n) Y Z := by
  cases n with
  | zero =>
    rw [Subsingleton.elim Y 0]
    simp [gen]
  | succ n =>
    by_cases hi : i ∈ Y
    · obtain ⟨B,rfl⟩ := Sym.exists_cons_of_mem hi
      rw [created,ann,of_apply,Matrix.one_apply,Sym.coe_cons,Multiset.count_cons_self]
      split <;> simp [amp_sq]
    · have hz : Y.toMultiset.count i = 0 := Multiset.count_eq_zero_of_notMem hi
      rw [missing _ _ _ _ hi,hz,Nat.cast_zero,zero_mul]

theorem reverse_product (i k : Fin q) (Y Z : Occ q n) :
    (ann n i * (ann n k)ᴴ) Y Z =
      if Sym.cons i Y = Sym.cons k Z then amp i Y * amp k Z else 0 := by
  rw [Matrix.mul_apply,row i Y (fun B => (ann n k)ᴴ B Z),conjTranspose_apply]
  rw [ann,of_apply]
  by_cases he : Sym.cons i Y = Sym.cons k Z
  · rw [ite_eq_left he.symm,ite_eq_left he,amp_star]
  · rw [ite_eq_right (Ne.symm he),ite_eq_right he,star_zero,mul_zero]

theorem cross (i k : Fin q) (h : i ≠ k) (Y Z : Occ q n) :
    (ann n i * (ann n k)ᴴ) Y Z = gen n k i Y Z := by
  rw [reverse_product]
  by_cases he : Sym.cons i Y = Sym.cons k Z
  · have hm : k ∈ Y := (Sym.mem_cons.mp (he.symm ▸ Sym.mem_cons_self k Z)).resolve_left h.symm
    cases n with
    | zero =>
      have hpos : 0 < Multiset.card Y.toMultiset :=
        lt_of_lt_of_le (Multiset.count_pos.mpr hm) (Multiset.count_le_card k _)
      rw [Sym.card_coe] at hpos
      omega
    | succ n =>
      obtain ⟨B,rfl⟩ := Sym.exists_cons_of_mem hm
      rw [ite_eq_left he,created,amp_cons _ _ _ h]
      rw [Sym.cons_swap] at he
      obtain rfl := (Sym.cons_inj_right _ _ _).mp he
      rw [amp_cons _ _ _ h.symm,ann,of_apply,ite_eq_left rfl,mul_comm]
  · rw [ite_eq_right he]
    cases n with
    | zero => simp [gen]
    | succ n =>
      by_cases hm : k ∈ Y
      · obtain ⟨B,rfl⟩ := Sym.exists_cons_of_mem hm
        rw [Sym.cons_swap] at he
        rw [created,ann,of_apply,ite_eq_right (mt (Sym.cons_inj_right _ _ _).mpr he),mul_zero]
      · rw [missing _ _ _ _ hm]

/-- One creation and one annihilation, including on the vacuum. -/
theorem ccr (n : ℕ) (i k : Fin q) :
    ann n i * (ann n k)ᴴ = gen n k i + if i = k then 1 else 0 := by
  ext Y Z
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl,Matrix.add_apply,reverse_product,diag]
    by_cases e : Y = Z
    · subst Z
      simp [amp_sq]
    · simp [Sym.cons_inj_right, e]
  · rw [ite_eq_right h,add_zero,cross _ _ h]

/-- Two annihilations in distinct or equal modes commute. -/
theorem commute (n : ℕ) (i k : Fin q) :
    ann n i * ann (n+1) k = ann n k * ann (n+1) i := by
  by_cases h : i = k
  · rw [h]
  ext Y Z
  rw [Matrix.mul_apply,Matrix.mul_apply,row i Y (fun B => ann (n+1) k B Z),
    row k Y (fun B => ann (n+1) i B Z),ann,ann,of_apply,of_apply,
    amp_cons _ _ _ (Ne.symm h),amp_cons _ _ _ h,Sym.cons_swap]
  split <;> simp [mul_comm]

/-- Sum of occupation numbers. -/
theorem total (q n : ℕ) : ∑ i : Fin q, gen n i i = (n:ℂ) • (1 : Endo q n) := by
  ext Y Z
  simp only [Matrix.sum_apply,diag,← Finset.sum_mul,← Nat.cast_sum,count_sum,
    Matrix.smul_apply,smul_eq_mul]

end ParticleLoss.Ladder
