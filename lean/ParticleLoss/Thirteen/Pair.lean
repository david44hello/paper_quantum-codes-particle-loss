/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Normal
public import ParticleLoss.Hanani.Classes
import Mathlib.Tactic

/-! # From labelled triples to the two intersection tables -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

variable {a b : Fin K}

theorem four_blocks (h : Resolution D r) (ha : a ≠ r) :
    ∃ T : Fin 4 → Finset Point, Function.Injective T ∧ ∀ B, D a B ↔ ∃ j, T j = B := by
  classical
  let F := univ.filter fun B : Finset Point => D a B ∧ B.card = 3
  have hf : F.card = 4 := by
    change Links.classSize D a 3 = 4
    have := (sizes_proof h).2 a ha
    omega
  let e := (Fintype.equivFinOfCardEq (show Fintype.card F = 4 by simpa using hf)).symm
  refine ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective,?_⟩
  intro B
  constructor
  · intro hb
    obtain ⟨j,hj⟩ := e.surjective ⟨B,mem_filter.mpr ⟨mem_univ _,hb,h.sts.size a B hb⟩⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (mem_filter.mp (e j).property).2.1

theorem partition (h : Resolution D r) (ha : a ≠ r) :
    ∃ R : Point → Label, Profile R ∧ (∀ i, R i = 4 ↔ ¬ Through D 3 i a) ∧
      ∀ i j, i ≠ j → (Together D a i j ↔ R i = R j) := by
  classical
  obtain ⟨T,inj,blocks⟩ := four_blocks h ha
  have ok (j) : D a (T j) := (blocks _).mpr ⟨j,rfl⟩
  have point (i : Point) : ∃ l : Label, (l = 4 ↔ ¬ Through D 3 i a) ∧
      ∀ j, l = Fin.castSucc j ↔ i ∈ T j := by
    by_cases hi : Through D 3 i a
    · obtain ⟨B,hb,_,him⟩ := hi
      obtain ⟨j,rfl⟩ := (blocks B).mp hb
      refine ⟨j.castSucc, iff_of_false (Fin.castSucc_ne_last j)
        (not_not.mpr ⟨T j,hb,h.sts.size _ _ hb,him⟩),?_⟩
      intro l
      rw [Fin.castSucc_inj]
      exact ⟨fun he => he ▸ him,fun hl =>
        inj (h.sts.packing a (T j) (T l) hb (ok l) i him hl)⟩
    · refine ⟨4, iff_of_true rfl hi,fun j => iff_of_false (Fin.castSucc_ne_last j).symm ?_⟩
      exact fun hm => hi ⟨T j,ok j,h.sts.size _ _ (ok j),hm⟩
  choose R hr using point
  have hole (i) := (hr i).1
  have hits (i j) := (hr i).2 j
  refine ⟨R,?_,hole,?_⟩
  · intro l
    induction l using Fin.lastCases with
    | last =>
      have e := h.almost a ha
      rw [Fintype.existsUnique_iff_card_one] at e
      change (univ.filter fun i => R i = 4).card = if (4 : Label) = 4 then 1 else 3
      simp only [hole,↓reduceIte]
      exact e
    | cast j =>
      have hs : (univ.filter fun i => R i = j.castSucc) = T j := by
        ext i
        simp only [mem_filter,mem_univ,true_and,hits]
      have ne : j.castSucc ≠ (4 : Label) := Fin.castSucc_ne_last j
      rw [hs,h.sts.size _ _ (ok j),ite_eq_right ne]
  intro i j ne
  constructor
  · rintro ⟨B,hb,hi,hj⟩
    obtain ⟨l,rfl⟩ := (blocks B).mp hb
    exact ((hits i l).mpr hi).trans ((hits j l).mpr hj).symm
  · intro eq
    generalize he : R j = x at eq
    induction x using Fin.lastCases with
    | last => exact (ne ((h.almost a ha).unique ((hole i).mp eq) ((hole j).mp he))).elim
    | cast l => exact ⟨T l,ok l,(hits i l).mp eq,(hits j l).mp he⟩

theorem pair_unique (h : Uniform D 3 2) {i j : Point} (ne : i ≠ j)
    (p : Together D a i j) (q : Together D b i j) : a = b := by
  obtain ⟨A,ha,hi,hj⟩ := p
  obtain ⟨B,hb,hu,hv⟩ := q
  have he : (a,A) = (b,B) := (h.steiner {i,j} (by simp [ne])).unique
    ⟨ha,h.size _ _ ha,insert_subset hi (singleton_subset_iff.mpr hj)⟩
    ⟨hb,h.size _ _ hb,insert_subset hu (singleton_subset_iff.mpr hv)⟩
  exact congrArg Prod.fst he

theorem paired_proof (h : Resolution D r) (ha : a ≠ r) (hb : b ≠ r) (ne : a ≠ b) :
    ∃ (t : Bool) (p : Equiv.Perm Point), ∀ i j, i ≠ j →
      (Together D a (p i) (p j) ↔ (place t i).1 = (place t j).1) ∧
      (Together D b (p i) (p j) ↔ (place t i).2 = (place t j).2) := by
  obtain ⟨R,hR,sR,tR⟩ := partition h ha
  obtain ⟨C,hC,sC,tC⟩ := partition h hb
  have sep (i) : R i ≠ 4 ∨ C i ≠ 4 := by
    by_cases hi : R i = 4
    · exact Or.inr fun hj => ne ((missed_once h.sts h.count i).unique
        ((sR i).mp hi) ((sC i).mp hj))
    exact Or.inl hi
  have inj : Function.Injective fun i => (R i, C i) := by
    intro i j he
    by_contra hn
    exact ne (pair_unique h.sts hn ((tR i j hn).mpr (congrArg Prod.fst he))
      ((tC i j hn).mpr (congrArg Prod.snd he)))
  obtain ⟨t,p,he⟩ := normal_proof R C hR hC sep inj
  exact ⟨t,p,fun i j hn => ⟨(tR _ _ (p.injective.ne hn)).trans (he i j).1,
    (tC _ _ (p.injective.ne hn)).trans (he i j).2⟩⟩

end ParticleLoss.Thirteen
