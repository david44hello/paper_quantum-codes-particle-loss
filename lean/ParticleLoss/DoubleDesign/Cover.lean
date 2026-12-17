/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DoubleDesign.Rows
import Mathlib.Tactic

/-! # Triples on the two halves -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DoubleDesign
open Finset ParticleLoss.Families ParticleLoss.Pairing
variable {q K L : ℕ} {D : Blocks q K} {F : Cross q L}

abbrev Place (K L q : ℕ) := Label K L × Two q

def Fits (D : Blocks q K) (F : Cross q L) (A B : Side q) (p : Place K L q) : Prop :=
  row D F p.1 p.2 ∧ A ⊆ p.2.1 ∧ B ⊆ p.2.2

theorem pure (h : Augmented D) (g : Crossed F) (A : Side q) (ha : A.card = 3) :
    ∃! p, Fits D F A ∅ p := by
  obtain ⟨⟨k,C⟩,⟨hc,hc4,hac⟩,hu⟩ := h.quads A ha
  refine ⟨(.inl k,C,∅),⟨Or.inl ⟨hc,hc4,rfl⟩,hac,Subset.rfl⟩,?_⟩
  rintro ⟨l,B,E⟩ ⟨hl,hb,_⟩
  have hle : 3 ≤ B.card := ha ▸ card_le_card hb
  cases l with
  | inl l =>
    rw [row] at hl
    rcases hl with ⟨hd,he,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,he,_⟩
    · have eq : (l,B) = (k,C) := hu (l,B) ⟨hd,he,hb⟩
      exact congrArg (fun t : Fin K × Side q => ((.inl t.1 : Label K L),t.2,(∅ : Side q))) eq
    · simp at hle
    · omega
  | inr l =>
    have he := (g.shape l B E hl).1
    omega

theorem mixed_old (A : Side q) (ha : A.card = 2) (y : Fin q)
    {k : Fin K} {C E : Side q} (hp : Fits D F A {y} (.inl k,C,E)) :
    D k A ∧ C = A ∧ E = A ∧ y ∈ A := by
  obtain ⟨hr,hc,he⟩ := hp
  change A ⊆ C at hc
  have hy : y ∈ E := singleton_subset_iff.mp he
  rw [row] at hr
  rcases hr with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨hd,h2,eq⟩
  · simp at hy
  · have := card_le_card hc
    simp [ha] at this
  · have e : A = C := eq_of_subset_of_card_le hc (le_of_eq (h2.trans ha.symm))
    subst E
    subst A
    exact ⟨hd,rfl,rfl,hy⟩

theorem mixed_new (g : Crossed F) (A : Side q) (ha : A.card = 2) (y : Fin q)
    {l : Fin L} {C E : Side q} (hp : Fits D F A {y} (.inr l,C,E)) :
    C = A ∧ F l A E ∧ y ∈ E ∧ y ∉ A := by
  obtain ⟨hr,hc,he⟩ := hp
  have hy : y ∈ E := singleton_subset_iff.mp he
  obtain ⟨hs,_,hd⟩ := g.shape l C E hr
  have eq : A = C := eq_of_subset_of_card_le hc (le_of_eq (hs.trans ha.symm))
  subst C
  exact ⟨rfl,hr,hy,fun h => disjoint_left.mp hd h hy⟩

theorem key_edge_of_pairs (h : Augmented D) {A : Side q} (ha : A.card = 2) :
    ∃! k, D k A := by
  obtain ⟨⟨k,B⟩,⟨hb,hc,hs⟩,hu⟩ := h.pairs A ha
  have eq : A = B := eq_of_subset_of_card_le hs (le_of_eq (hc.trans ha.symm))
  subst B
  exact ⟨k,hb,fun l hl => congrArg Prod.fst (hu (l,A) ⟨hl,ha,Subset.rfl⟩)⟩

theorem mixed (h : Augmented D) (g : Crossed F) (A : Side q) (ha : A.card = 2) (y : Fin q) :
    ∃! p, Fits D F A {y} p := by
  by_cases hy : y ∈ A
  · obtain ⟨k,hk,hu⟩ := key_edge_of_pairs h ha
    refine ⟨(.inl k,A,A),⟨Or.inr (Or.inr ⟨hk,ha,rfl⟩),Subset.rfl,singleton_subset_iff.mpr hy⟩,?_⟩
    rintro ⟨l|l,C,E⟩ hp
    · obtain ⟨hd,rfl',he,_⟩ := mixed_old A ha y hp
      rw [rfl',he,hu l hd]
    · exact ((mixed_new g A ha y hp).2.2.2 hy).elim
  · obtain ⟨⟨l,B⟩,⟨hl,hb⟩,hu⟩ := g.pairLeft A ha y hy
    refine ⟨(.inr l,A,B),⟨hl,Subset.rfl,singleton_subset_iff.mpr hb⟩,?_⟩
    rintro ⟨k|k,C,E⟩ hp
    · exact (hy (mixed_old A ha y hp).2.2.2).elim
    · obtain ⟨hc,hk,he,_⟩ := mixed_new g A ha y hp
      subst C
      have eq : (k,E) = (l,B) := hu (k,E) ⟨hk,he⟩
      exact congrArg (fun t : Fin L × Side q => ((.inr t.1 : Label K L),A,t.2)) eq

end ParticleLoss.DoubleDesign
