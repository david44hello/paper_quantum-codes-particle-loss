/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DoubleDesign.Cover
import Mathlib.Tactic

/-! # Transport to the doubled point set -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DoubleDesign
open Finset ParticleLoss.Families ParticleLoss.Pairing
variable {q K L : ℕ} {D : Blocks q K} {F : Cross q L}

theorem majority (h : Augmented D) (g : Crossed F) (A B : Side q)
    (total : A.card + B.card = 3) (ha : 2 ≤ A.card) : ∃! p, Fits D F A B p := by
  rcases (show B.card = 0 ∨ B.card = 1 by omega) with hb|hb
  · have e : A.card = 3 := by omega
    rw [card_eq_zero.mp hb]
    exact pure h g A e
  · have e : A.card = 2 := by omega
    obtain ⟨y,rfl⟩ := card_eq_one.mp hb
    exact mixed h g A e y

theorem unique (h : Augmented D) (g : Crossed F) (A B : Side q)
    (total : A.card + B.card = 3) : ∃! p, Fits D F A B p := by
  by_cases ha : 2 ≤ A.card
  · exact majority h g A B total ha
  obtain ⟨⟨j,p⟩,⟨hp,hb,hc⟩,hu⟩ := majority h (reflected g) B A (by omega) (by omega)
  refine ⟨(j,p.swap),⟨(swap_iff _ _).mpr hp,hc,hb⟩,?_⟩
  rintro ⟨l,t⟩ ⟨hl,ht,hb⟩
  exact congrArg (fun s : Place K L q => (s.1,s.2.swap))
    (hu (l,t.swap) ⟨(swap_iff _ _).mp hl,hb,ht⟩)

theorem card (A : Finset (Fin (q+q))) :
    (halves q A).1.card + (halves q A).2.card = A.card := by
  let e : Fin (q+q) ≃ (Fin q ⊕ Fin q) := finSumFinEquiv.symm
  exact (card_toLeft_add_card_toRight (u := A.map e.toEmbedding)).trans (by rw [card_map])

theorem subset (A B : Finset (Fin (q+q))) :
    A ⊆ B ↔ (halves q A).1 ⊆ (halves q B).1 ∧ (halves q A).2 ⊆ (halves q B).2 := by
  let e : Fin (q+q) ≃ (Fin q ⊕ Fin q) := finSumFinEquiv.symm
  rw [← map_subset_map (f := e.toEmbedding)]
  exact (Finset.sumEquiv (α := Fin q) (β := Fin q)).le_iff_le.symm

/-- Every triple has a unique labelled quadruple. -/
theorem triples (h : Augmented D) (g : Crossed F) :
    Uniform (design D F) 4 3 := by
  have sz (k B) (hb : design D F k B) : B.card = 4 :=
    (card B).symm.trans (size g hb)
  refine ⟨sz,(partition h g).1,?_⟩
  intro A ha
  let e : (Fin (K+L) × Finset (Fin (q+q))) ≃ Place K L q :=
    Equiv.prodCongr finSumFinEquiv.symm (halves q)
  have tr (p : Fin (K+L) × Finset (Fin (q+q))) :
      (design D F p.1 p.2 ∧ p.2.card = 4 ∧ A ⊆ p.2) ↔
        Fits D F (halves q A).1 (halves q A).2 (e p) := by
    rw [subset]
    exact ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,sz _ _ u.1,u.2⟩⟩
  exact (e.existsUnique_congr tr).mpr (unique h g _ _ ((card A).trans ha))

/-- An augmented resolution at even order gives an ordinary one at twice the order. -/
theorem doubling (hq : 2 ≤ q) (he : Even q) (h : Augmented D) :
    ∃ m, ∃ Q : Blocks (q+q) m, Uniform Q 4 3 ∧ Full Q := by
  obtain ⟨L,F,g⟩ := exists_cross hq he
  exact ⟨K+L,design D F,triples h g,(partition h g).2⟩

end ParticleLoss.DoubleDesign
