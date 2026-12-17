/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Decoder
public import ParticleLoss.Majorana.Planes
import Mathlib.Tactic

/-! # Annihilation in the linear span of two single errors -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

theorem annihilation_proof (i : Mode) (v : State) :
    lower i v = (2 : ℂ)⁻¹ •
      (error (some (i,false)) v + Complex.I • error (some (i,true)) v) := by
  funext B
  simp only [error,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul, ← mul_assoc,
    Complex.I_mul_I]
  ring

theorem crossings (i : Mode) (Y : Sector 8 3) (hi : i ∉ Y.val) :
    Nested.sign (N := 4) true Y (singleMode i) = -sign i Y.val := by
  have eq : ((Y.val ×ˢ {i}).filter fun p => p.2 < p.1) =
      (Y.val.filter fun j => i < j) ×ˢ {i} := by
    ext ⟨j,k⟩
    simp only [mem_filter,mem_product,mem_singleton]
    grind
  have he : (Y.val.filter (fun j => ¬ j < i)) = Y.val.filter (fun j => i < j) := by
    ext j
    simp only [mem_filter]
    have : j ∈ Y.val → j ≠ i := by rintro hj rfl; contradiction
    grind
  have hc := card_filter_add_card_filter_not (s := Y.val) (fun j => j < i)
  rw [he,Y.property] at hc
  simp only [Nested.sign,singleMode,↓reduceIte,eq,card_product,card_singleton,mul_one,sign]
  generalize (Y.val.filter (fun j => j < i)).card = a at hc ⊢
  generalize (Y.val.filter (fun j => i < j)).card = b at hc ⊢
  have le : a ≤ 3 := by omega
  rw [show b = 3-a by omega]
  interval_cases a <;> norm_num

theorem one_loss_proof (i : Mode) (v : Sector 8 4 → ℂ) (Y : Sector 8 3) :
    Nested.splitLoss 8 4 1 true v Y (singleMode i) =
      -(scale 4 * lower i (embed v) Y.val) := by
  have he : Y.val ∪ (singleMode i).val = insert i Y.val := by simp [singleMode]
  by_cases hi : i ∈ Y.val
  · have bad : (Y.val ∪ (singleMode i).val).card ≠ 4 := by
      rw [he,insert_eq_of_mem hi,Y.property]
      decide
    rw [Nested.splitLoss,dite_eq_right bad,lower,ite_eq_left hi,mul_zero,neg_zero]
  have hm : (insert i Y.val).card = 4 := by rw [card_insert_of_notMem hi,Y.property]
  have good : (Y.val ∪ (singleMode i).val).card = 4 := by rw [he,hm]
  have sub : (⟨Y.val ∪ (singleMode i).val,good⟩ : Sector 8 4) = ⟨insert i Y.val,hm⟩ :=
    Subtype.ext he
  rw [Nested.splitLoss,dite_eq_left good,crossings i Y hi,sub,Nat.choose_one_right,
    lower,ite_eq_right hi,embed,dite_eq_left hm]
  ring

end ParticleLoss.Majorana
