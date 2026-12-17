/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiDevelopment.Model
import Mathlib.Tactic

/-! # Change the reference point of a translated row -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiDevelopment
open Finset Families Hanani
variable {A C I : Type} [AddCommGroup A] [Fintype A] [Fintype C] [Fintype I]
variable {f : I → Point C A → ℕ} {r : Point C A → ℕ}
def reindex (x : A) : Label I A ≃ Label I A :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl I) (Equiv.addLeft x))

theorem with_infinity (h : Valid f r) (b : C) (x : A) :
    ∃! j, together (row f r j) none (some (b,x)) := by
  have he (j : Label I A) : together (row f r j) none (some (b,x)) ↔
      together (row f r (reindex x j)) none (some (b,0)) := by
    rcases j with _ | ⟨i,k⟩
    · change together r none _ ↔ together r none _
      simp [together,h.free]
    · change (f i none ≠ 0 ∧ f i none = f i (some (b,x+k))) ↔
        (f i none ≠ 0 ∧ f i none = f i (some (b,0+(x+k))))
      rw [zero_add]
  exact (Equiv.existsUnique_congr (reindex x) he).mpr (h.infinity b)

theorem pairs_proof (h : Valid f r) (p q : Point C A) (ne : p ≠ q) :
    ∃! j, together (row f r j) p q := by
  rcases p with _ | ⟨b,x⟩ <;> rcases q with _ | ⟨c,y⟩
  · exact (ne rfl).elim
  · exact with_infinity h c y
  · have rev (u : Point C A → ℕ) : together u (some (b,x)) none ↔
        together u none (some (b,x)) := by
      unfold together
      constructor
      · exact fun ⟨nz,he⟩ => ⟨he ▸ nz,he.symm⟩
      · exact fun ⟨nz,he⟩ => ⟨he ▸ nz,he.symm⟩
    simp only [rev]
    exact with_infinity h b x
  · have hd : b ≠ c ∨ y-x ≠ 0 := by
      by_contra! he
      exact ne (congrArg some (Prod.ext he.1 (sub_eq_zero.mp he.2).symm))
    have he (j : Label I A) : together (row f r j) (some (b,x)) (some (c,y)) ↔
        together (row f r (reindex x j)) (some (b,0)) (some (c,y-x)) := by
      rcases j with _ | ⟨i,k⟩
      · exact h.invariant b c x y
      · change together (f i) (some (b,x+k)) (some (c,y+k)) ↔
          together (f i) (some (b,0+(x+k))) (some (c,y-x+(x+k)))
        rw [zero_add,show y-x+(x+k) = y+k by abel]
    exact (Equiv.existsUnique_congr (reindex x) he).mpr (h.diff b c _ hd)

theorem sizes_proof (h : Valid f r) (j : Label I A) : triples (row f r j) := by
  rcases j with _ | ⟨i,k⟩
  · exact h.residual
  intro p hp
  rw [← h.sizes i (shift k p) hp]
  apply card_equiv (shift k)
  intro x
  simp only [mem_filter, mem_univ, true_and]
  rfl

theorem omission_proof (h : Valid f r) (j : Label I A) (hj : j ≠ none) :
    ∃! p, row f r j p = 0 := by
  rcases j with _ | ⟨i,k⟩
  · exact (hj rfl).elim
  exact ((shift (C := C) k).existsUnique_congr
    (fun p => show row f r (some (i,k)) p = 0 ↔ f i (shift k p) = 0 from Iff.rfl)).mpr (h.hole i)

end ParticleLoss.HananiDevelopment
