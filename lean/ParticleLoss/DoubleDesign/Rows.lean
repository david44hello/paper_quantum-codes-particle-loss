/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DoubleDesign.Model
public import ParticleLoss.Pairing.Statements
import Mathlib.Tactic

/-! # Each doubled row partitions both halves -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DoubleDesign
open Finset ParticleLoss.Families ParticleLoss.Pairing
variable {q K L : ℕ} {D : Blocks q K} {F : Cross q L}

def mirror (F : Cross q L) : Cross q L := fun l A B => F l B A

theorem reflected (g : Crossed F) : Crossed (mirror F) := by
  refine ⟨?_,?_,?_,g.pairRight,g.pairLeft⟩
  · intro j A B h
    obtain ⟨hb,ha,hd⟩ := g.shape j B A h
    exact ⟨ha,hb,hd.symm⟩
  · intro j x
    obtain ⟨⟨A,B⟩,⟨he,hx⟩,hu⟩ := g.right j x
    exact ⟨(B,A),⟨he,hx⟩,fun p hp => congrArg Prod.swap (hu p.swap hp)⟩
  · intro j x
    obtain ⟨⟨A,B⟩,⟨he,hx⟩,hu⟩ := g.left j x
    exact ⟨(B,A),⟨he,hx⟩,fun p hp => congrArg Prod.swap (hu p.swap hp)⟩

theorem swap_iff (j : Label K L) (p : Two q) :
    row D F j p ↔ row D (mirror F) j p.swap := by
  obtain ⟨A,B⟩ := p
  cases j with
  | inl k => simp only [row,Prod.swap_prod_mk]; grind
  | inr => rfl

theorem size (g : Crossed F) {j : Label K L} {p : Two q} (hp : row D F j p) :
    p.1.card + p.2.card = 4 := by
  obtain ⟨A,B⟩ := p
  cases j with
  | inl k =>
    simp only [row] at hp
    rcases hp with ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ <;> simp [h]
  | inr l =>
    obtain ⟨ha,hb,_⟩ := g.shape l A B hp
    simp [ha,hb]

theorem original (h : Augmented D) (k : Fin K) (x : Fin q) :
    ∃! p : Two q, row D F (.inl k) p ∧ x ∈ p.1 := by
  obtain ⟨A,ha,hx⟩ := h.full k x
  let B : Side q := if A.card = 2 then A else ∅
  have hr : row D F (.inl k) (A,B) := by
    rcases h.size k A ha with e|e
    · exact Or.inl ⟨ha,e,ite_eq_right (by omega)⟩
    · exact Or.inr (Or.inr ⟨ha,e,ite_eq_left e⟩)
  refine ⟨(A,B),⟨hr,hx⟩,?_⟩
  rintro ⟨C,E⟩ ⟨hc,hy⟩
  change x ∈ C at hy
  rw [row] at hc
  rcases hc with ⟨hd,he,rfl⟩ | ⟨_,_,rfl⟩ | ⟨hd,he,rfl⟩
  · have eq := h.packing k C A hd ha x hy hx
    subst C
    simp [B,he]
  · simp at hy
  · have eq := h.packing k E A hd ha x hy hx
    subst E
    simp [B,he]

theorem left (h : Augmented D) (g : Crossed F) (j : Label K L) (x : Fin q) :
    ∃! p : Two q, row D F j p ∧ x ∈ p.1 := by
  cases j with
  | inl k => exact original h k x
  | inr l => exact g.left l x

theorem right (h : Augmented D) (g : Crossed F) (j : Label K L) (x : Fin q) :
    ∃! p : Two q, row D F j p ∧ x ∈ p.2 := by
  obtain ⟨p,⟨hp,hx⟩,hu⟩ := left h (reflected g) j x
  refine ⟨p.swap,⟨(swap_iff _ _).mpr hp,hx⟩,?_⟩
  intro t ht
  exact congrArg Prod.swap (hu t.swap ⟨(swap_iff _ _).mp ht.1,ht.2⟩)

theorem cover (h : Augmented D) (g : Crossed F) (k : Fin (K+L)) (x : Fin (q+q)) :
    ∃! B : Finset (Fin (q+q)), design D F k B ∧ x ∈ B := by
  let e : (Fin q ⊕ Fin q) ≃ Fin (q+q) := finSumFinEquiv
  let j : Label K L := finSumFinEquiv.symm k
  obtain ⟨i|i,rfl⟩ := e.surjective x
  · have hm (B : Finset (Fin (q+q))) : i ∈ (halves q B).1 ↔ e (.inl i) ∈ B := by
      change i ∈ (B.map e.symm.toEmbedding).toLeft ↔ _
      rw [mem_toLeft,mem_map_equiv,Equiv.symm_symm]
    exact ((halves q).existsUnique_congr (fun B => and_congr_right
      (fun _ => (hm B).symm))).mpr (left h g j i)
  · have hm (B : Finset (Fin (q+q))) : i ∈ (halves q B).2 ↔ e (.inr i) ∈ B := by
      change i ∈ (B.map e.symm.toEmbedding).toRight ↔ _
      rw [mem_toRight,mem_map_equiv,Equiv.symm_symm]
    exact ((halves q).existsUnique_congr (fun B => and_congr_right
      (fun _ => (hm B).symm))).mpr (right h g j i)

/-- Every row partitions both copies of the point set. -/
theorem partition (h : Augmented D) (g : Crossed F) :
    Packing (design D F) ∧ Full (design D F) := by
  exact ⟨fun k _ _ ha hb i hi hj => (cover h g k i).unique ⟨ha,hi⟩ ⟨hb,hj⟩,
    fun k i => (cover h g k i).exists⟩

end ParticleLoss.DoubleDesign
