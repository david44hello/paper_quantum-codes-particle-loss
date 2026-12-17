/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Examples
import Mathlib.Tactic

/-! # The two fermionic signs in the nine-mode example -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

def rowBlock : Sector 9 3 := ⟨{0,1,2}, by decide⟩
def colBlock : Sector 9 3 := ⟨{1,4,7}, by decide⟩

theorem illustrated (E : Design 9 3 1 4) (link : Linked lines E) :
    survivor E 0 erased = horizontal ∧ survivor E 1 erased = vertical := by
  have hr : rowBlock = parent E 0 erased :=
    (E.local_unique 0 erased).choose_spec.2 rowBlock
      ⟨(link 0 rowBlock).mpr ternary_lines.2.2.1,by decide⟩
  have hc : colBlock = parent E 1 erased :=
    (E.local_unique 1 erased).choose_spec.2 colBlock
      ⟨(link 1 colBlock).mpr ternary_lines.2.2.2,by decide⟩
  constructor
  · apply Subtype.ext
    change (parent E 0 erased).val \ erased.val = horizontal.val
    rw [← hr]
    decide
  · apply Subtype.ext
    change (parent E 1 erased).val \ erased.val = vertical.val
    rw [← hc]
    decide

theorem signed_factors (E : Design 9 3 1 4) (link : Linked lines E) :
    eta E (fun _ => 1) true 0 erased = -1 ∧ eta E (fun _ => 1) true 1 erased = 1 := by
  obtain ⟨r,c⟩ := illustrated E link
  have odd : ((horizontal.val ×ˢ erased.val).filter fun p => p.2 < p.1).card = 1 := by decide
  have even : ((vertical.val ×ˢ erased.val).filter fun p => p.2 < p.1).card = 2 := by decide
  simp only [eta, r, c, one_mul, sign, ↓reduceIte, odd, even, pow_one, neg_sq, one_pow,
    and_self]

private theorem third : scale (Nat.choose 9 1) = 1/3 := by
  rw [Nat.choose_one_right]
  have hs : Real.sqrt (9:ℝ) = 3 := by
    rw [show (9:ℝ) = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
  norm_num [scale, hs, div_eq_mul_inv]

theorem opposite_signs (E : Design 9 3 1 4) (link : Linked lines E) :
    survivor E 0 erased = horizontal ∧ survivor E 1 erased = vertical ∧
    Nested.splitLoss 9 3 1 true (Nested.word E (fun _ => 1) 0) horizontal erased = -1/3 ∧
    Nested.splitLoss 9 3 1 true (Nested.word E (fun _ => 1) 1) vertical erased = 1/3 ∧
    Nested.decoder E (fun _ => 1) true erased 0 horizontal = -1 ∧
    Nested.decoder E (fun _ => 1) true erased 1 vertical = 1 ∧
    ∀ (x : Fin 4 → ℂ) k, decode (Nested.decoder E (fun _ => 1) true)
      (Nested.splitLoss 9 3 1 true (encode (Nested.word E (fun _ => 1)) x))
      erased k erased = x k / 3 := by
  obtain ⟨r,c⟩ := illustrated E link
  obtain ⟨u,v⟩ := signed_factors E link
  refine ⟨r,c,?_,?_,?_,?_,?_⟩
  · rw [split_word, r, ite_eq_left rfl, u, third]
    ring
  · rw [split_word, c, ite_eq_left rfl, v, third, one_mul]
  · simp only [Nested.decoder,r,↓reduceIte,u,map_neg,map_one]
  · simp only [Nested.decoder,c,↓reduceIte,v,map_one]
  · intro x k
    rw [factor E (phase_one E), ite_eq_left rfl, third]
    ring

end ParticleLoss.Affine
