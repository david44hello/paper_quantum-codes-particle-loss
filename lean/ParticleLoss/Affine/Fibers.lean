/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model
import Mathlib.Tactic

/-! # Resolutions from separated level sets -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {r t : ℕ}

theorem fiber_system (u : Fin K → Fin q → Fin r)
    (size : ∀ k a, (level u k a).card = N)
    (sep : ∀ k a l b, (k,a) ≠ (l,b) → (level u k a ∩ level u l b).card < t)
    (count : K*r*N.choose t = q.choose t) :
    Uniform (fibers u) N t ∧ Full (fibers u) := by
  let block : Fin K × Fin r → Finset (Fin q) := fun p => level u p.1 p.2
  let parts := fun p => (block p).powersetCard t
  have uniq {A : Finset (Fin q)} {p s} (ha : A ∈ parts p) (hb : A ∈ parts s) : p = s := by
    by_contra ne
    have le : A ⊆ block p ∩ block s :=
      subset_inter (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1
    have hc := card_le_card le
    rw [(mem_powersetCard.mp ha).2] at hc
    exact (not_lt_of_ge hc) (sep p.1 p.2 s.1 s.2 ne)
  have disj : ((univ : Finset (Fin K × Fin r)) : Set (Fin K × Fin r)).PairwiseDisjoint parts := by
    intro p _ s _ ne
    exact disjoint_left.mpr fun _ ha hb => ne (uniq ha hb)
  have cover : univ.biUnion parts = (univ : Finset (Fin q)).powersetCard t := by
    apply eq_of_subset_of_card_le
    · intro A ha
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp ha
      exact mem_powersetCard_univ.mpr (mem_powersetCard.mp hp).2
    · rw [card_biUnion disj]
      simp only [parts,block,card_powersetCard,size,sum_const,card_univ,Fintype.card_prod,
        Fintype.card_fin,smul_eq_mul,count,le_refl]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro k B ⟨a,rfl⟩
    exact size k a
  · rintro k B C ⟨a,rfl⟩ ⟨b,rfl⟩ i hi hj
    have eq := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    rw [eq]
  · intro A hc
    have ha : A ∈ univ.biUnion parts := by rw [cover,mem_powersetCard_univ,hc]
    obtain ⟨⟨k,a⟩,_,hp⟩ := mem_biUnion.mp ha
    refine ⟨(k,level u k a),⟨⟨a,rfl⟩,size k a,(mem_powersetCard.mp hp).1⟩,?_⟩
    rintro ⟨l,C⟩ ⟨⟨b,hb⟩,_,hs⟩
    change C = level u l b at hb
    subst C
    have eq : (l,b) = (k,a) := uniq (mem_powersetCard.mpr ⟨hs,hc⟩) hp
    exact congrArg (fun p : Fin K × Fin r => (p.1,block p)) eq
  · intro k i
    exact ⟨level u k (u k i),⟨_,rfl⟩,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩

end ParticleLoss.Affine
