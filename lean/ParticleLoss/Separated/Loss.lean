/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Separated.Model
public import ParticleLoss.SquareFree.Statements
import Mathlib.Tactic

/-! # The loss matrix of a separated support -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Separated
open Finset Nested Balance
open scoped ComplexConjugate
variable {q N t K : ℕ} {F : Finset (Sector q N)}

theorem distance_proof (F : Finset (Sector q N)) (t : ℕ) :
    Packing F t ↔ ∀ B ∈ F, ∀ C ∈ F, B ≠ C →
      t+1 ≤ ((B.val \ C.val).card + (C.val \ B.val).card) / 2 := by
  unfold Packing
  apply forall_congr'
  intro B
  apply forall_congr'
  intro _
  apply forall_congr'
  intro C
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [card_sdiff,card_sdiff,inter_comm C.val B.val,B.property,C.property]
  have h := card_le_card (show B.val ∩ C.val ⊆ B.val from inter_subset_left)
  rw [B.property] at h
  omega

theorem probabilities_proof (ht : t ≤ N) (B : F) :
    Probability (prob F t B) := by
  have hn : (N.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  constructor
  · intro T
    unfold prob
    split <;> positivity
  · unfold prob
    rw [← sum_filter,sum_const,SquareFree.subset_count,B.val.property,nsmul_eq_mul,
      mul_inv_cancel₀ hn]

theorem diagonal_term (fermion : Bool) {v w : Sector q N → ℂ} (hv : Supported F v)
    (Y : Sector q (N-t)) (T : Sector q t) :
    splitLoss q N t fermion v Y T * conj (splitLoss q N t fermion w Y T) =
      ∑ B : F, if Y.val ∪ T.val = B.val.val then
        (N.choose t : ℂ)⁻¹ * (v B.val * conj (w B.val)) else 0 := by
  by_cases h : (Y.val ∪ T.val).card = N
  · let B : Sector q N := ⟨Y.val ∪ T.val,h⟩
    rw [splitLoss,splitLoss,dite_eq_left h,dite_eq_left h,map_mul,map_mul,
      mul_mul_mul_comm, mul_mul_mul_comm (v B),sign_unit,conj_scale,scale_sq,mul_one,mul_comm]
    by_cases hb : B ∈ F
    · rw [sum_eq_single (⟨B,hb⟩ : F)]
      · exact (ite_eq_left (show Y.val ∪ T.val = B.val from rfl)).symm
      · intro C _ hc
        exact ite_eq_right fun h' => hc (Subtype.ext (Subtype.ext h'.symm))
      · simp
    · rw [hv B hb,zero_mul,mul_zero]
      symm
      apply sum_eq_zero
      intro C _
      apply ite_eq_right
      intro h'
      exact hb ((show C.val = B from Subtype.ext h'.symm) ▸ C.property)
  · simp only [splitLoss,dite_eq_right h,zero_mul]
    symm
    apply sum_eq_zero
    intro B _
    exact ite_eq_right fun e => h ((congrArg Finset.card e).trans B.val.property)

theorem pattern_mass (ht : t ≤ N) (B : F) (T : Sector q t) (z : ℂ) :
    (∑ Y : Sector q (N-t), if Y.val ∪ T.val = B.val.val then
      (N.choose t : ℂ)⁻¹ * z else 0) = (prob F t B T : ℂ) * z := by
  unfold prob
  by_cases h : T.val ⊆ B.val.val
  · let Y : Sector q (N-t) := ⟨B.val.val \ T.val, by
      rw [card_sdiff_of_subset h, B.val.property, T.property]⟩
    rw [ite_eq_left h, sum_eq_single Y]
    · rw [ite_eq_left (show Y.val ∪ T.val = B.val.val from sdiff_union_of_subset h),
        Complex.ofReal_inv,Complex.ofReal_natCast]
    · intro Z _ ne
      exact ite_eq_right fun e => ne (Subtype.ext (SquareFree.join_left
        (Nat.sub_add_cancel ht) (Z := Z) (B := B.val) (T := T) e))
    · simp
  · rw [ite_eq_right h,Complex.ofReal_zero,zero_mul]
    apply sum_eq_zero
    intro Y _
    apply ite_eq_right
    intro e
    exact h (by rw [← e]; exact subset_union_right)

theorem no_cross (ht : t ≤ N) (hs : Packing F t) (fermion : Bool)
    {v w : Sector q N → ℂ} (hv : Supported F v) (hw : Supported F w)
    (Y : Sector q (N-t)) {T U : Sector q t} (ne : T ≠ U) :
    splitLoss q N t fermion v Y T * conj (splitLoss q N t fermion w Y U) = 0 := by
  by_cases ht' : (Y.val ∪ T.val).card = N
  · by_cases hu : (Y.val ∪ U.val).card = N
    · let B : Sector q N := ⟨Y.val ∪ T.val,ht'⟩
      let C : Sector q N := ⟨Y.val ∪ U.val,hu⟩
      rw [splitLoss,splitLoss,dite_eq_left ht',dite_eq_left hu]
      by_cases hb : B ∈ F
      · by_cases hc : C ∈ F
        · exfalso
          have hi := card_le_card (show Y.val ⊆ B.val ∩ C.val from
            subset_inter subset_union_left subset_union_left)
          rw [Y.property] at hi
          have eq : B = C := Classical.byContradiction fun h => (not_lt.mpr hi) (hs B hb C hc h)
          have e₁ := SquareFree.join_right (Nat.sub_add_cancel ht) (Z := Y) (T := T) (B := B) rfl
          have e₂ := SquareFree.join_right (Nat.sub_add_cancel ht) (Z := Y) (T := U) (B := C) rfl
          rw [eq] at e₁
          exact ne (Subtype.ext (e₁.trans e₂.symm))
        · rw [hw C hc,zero_mul,zero_mul,map_zero,mul_zero]
      · rw [hv B hb,zero_mul,zero_mul,zero_mul]
    · rw [splitLoss,splitLoss,dite_eq_right hu,map_zero,mul_zero]
  · rw [splitLoss,dite_eq_right ht',zero_mul]

/-- Different lost patterns have no coherence on a separated family.
The diagonal formula also retains the cross terms between codewords. -/
theorem loss_matrix_proof (ht : t ≤ N) (hs : Packing F t) (fermion : Bool)
    {v w : Sector q N → ℂ} (hv : Supported F v) (hw : Supported F w) (T U : Sector q t) :
    marginal (splitLoss q N t fermion v) (splitLoss q N t fermion w) T U =
      if T = U then ∑ B : F, (prob F t B T : ℂ) * (v B.val * conj (w B.val)) else 0 := by
  unfold marginal
  by_cases h : T = U
  · subst U
    rw [ite_eq_left rfl]
    simp_rw [diagonal_term fermion hv]
    rw [sum_comm]
    exact sum_congr rfl fun B _ => pattern_mass ht B T _
  · rw [ite_eq_right h]
    exact sum_eq_zero fun Y _ => no_cross ht hs fermion hv hw Y h

end ParticleLoss.Separated
