/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SlotCount.Model
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Incidence by counting occupied points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SlotCount
open Finset ParticleLoss.Relabel
variable {V I : Type}

/-- An occupied point in a row has one target, either a marked pair
or a triple obtained by deleting the point from its quadruple. -/
theorem count (V : Type) [Fintype V] :
    Fintype.card (Target V) =
      (Fintype.card V).choose 3 + 2*(Fintype.card V).choose 2 := by
  change Fintype.card (Subsets V 3 ⊕ (Σ A : Subsets V 2, ↥A.val)) = _
  rw [Fintype.card_sum,Fintype.card_sigma]
  have h (A : Subsets V 2) : Fintype.card ↥A.val = 2 := (Fintype.card_coe _).trans A.property
  simp only [h,Finset.sum_const,card_univ,smul_eq_mul,Subsets,Fintype.card_finset_len]
  rw [mul_comm]

variable {D : Table V I} {X : I → Finset V} {E : Finset V → Prop}

section
variable [DecidableEq V]

def Hit (D : Table V I) (s : Slot X) : Target V → Prop
  | .inl A => ∃ B, D s.1 B ∧ B.card = 4 ∧ s.2.val ∈ B ∧ B.erase s.2.val = A.val
  | .inr ⟨A,x⟩ => D s.1 A.val ∧ s.2.val = x.val

theorem either_size (h : CoversAll D X E) {s : Slot X} {A : Subsets V 3}
    {p : Σ B : Subsets V 2, ↥B.val} (ha : Hit D s (.inl A)) (hp : Hit D s (.inr p)) :
    False := by
  obtain ⟨B,hb,hc,hx,_⟩ := ha
  obtain ⟨C,y⟩ := p
  obtain ⟨hd,he⟩ := hp
  have heq : B = C.val := (h.row _ _ s.2.property).unique ⟨hb,hx⟩
    ⟨hd,he.symm ▸ y.property⟩
  rw [heq,C.property] at hc
  contradiction

theorem functional (h : CoversAll D X E) (s : Slot X) (a b : Target V)
    (ha : Hit D s a) (hb : Hit D s b) : a = b := by
  rcases a with A | ⟨A,x⟩ <;> rcases b with B | ⟨B,y⟩
  · obtain ⟨C,hc,_,hx,he⟩ := ha
    obtain ⟨F,hf,_,hy,he'⟩ := hb
    have eq := (h.row _ _ s.2.property).unique ⟨hc,hx⟩ ⟨hf,hy⟩
    subst F
    exact congrArg Sum.inl (Subtype.ext (he.symm.trans he'))
  · exact (either_size h ha hb).elim
  · exact (either_size h hb ha).elim
  · obtain ⟨hA,hx⟩ := ha
    obtain ⟨hB,hy⟩ := hb
    have eq : A = B := Subtype.ext ((h.row _ _ s.2.property).unique
      ⟨hA,hx.symm ▸ x.property⟩ ⟨hB,hy.symm ▸ y.property⟩)
    subst B
    rw [show x = y from Subtype.ext (hx.symm.trans hy)]

theorem exists_hit (h : CoversAll D X E) (a : Target V) (ha : E (points a)) :
    ∃ s : Slot X, Hit D s a := by
  rcases a with A | ⟨A,x⟩
  · obtain ⟨i,B,hb,hc,hsub⟩ := h.quads A.val A.property ha
    obtain ⟨x,hx,rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub,by rw [A.property,hc]⟩
    have hj := mem_insert_self x A.val
    exact ⟨⟨i,x,h.support _ _ hb hj⟩,_,hb,hc,hj,erase_insert hx⟩
  · obtain ⟨i,B,hb,hc,hsub⟩ := h.pairs A.val A.property ha
    have he := eq_of_subset_of_card_le hsub (le_of_eq (hc.trans A.property.symm))
    subst B
    exact ⟨⟨i,x.val,h.support _ _ hb x.property⟩,hb,rfl⟩

def Sharp (D : Table V I) (X : I → Finset V) (E : Finset V → Prop) : Prop :=
  ∀ (s : Slot X) (a : Target V), Hit D s a →
    E (points a) ∧ ∀ u : Slot X, Hit D u a → u = s

theorem sharp [Fintype V] [Fintype I] (h : CoversAll D X E)
    (hc : Fintype.card (Slot X) ≤ Nat.card {p : Target V // E (points p)}) :
    Sharp D X E := by
  classical
  let W := {p : Target V // E (points p)}
  choose f hf using fun w : W => exists_hit h w.val w.property
  have hinj : Function.Injective f := by
    intro a b he
    exact Subtype.ext (functional h _ _ _ (hf a) (he.symm ▸ hf b))
  rw [Nat.card_eq_fintype_card] at hc
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,le_antisymm (Fintype.card_le_of_injective f hinj) hc⟩
  intro s a hs
  obtain ⟨w,rfl⟩ := bij.surjective s
  have he := functional h _ _ _ hs (hf w)
  subst a
  refine ⟨w.property,?_⟩
  intro u hu
  obtain ⟨v,rfl⟩ := bij.surjective u
  exact congrArg f (Subtype.ext (functional h _ _ _ (hf v) hu))

end

end ParticleLoss.SlotCount
