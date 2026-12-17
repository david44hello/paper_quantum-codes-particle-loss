/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LineGlue.Rows
import Mathlib.Tactic

/-! # Pairs and triples in the combined resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen
variable {V I : Type}

variable {L : I → Finset V} {D : Sheets V I} {H : Completion V I}

theorem forced_line (hl : UniqueLine L) {S : Finset (Option V)}
    (hs : 1 < (eraseNone S).card) {i j : I} (hi : S ⊆ insertNone (L i))
    (hj : S ⊆ insertNone (L j)) : i = j := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hs
  rw [mem_eraseNone] at hx hy
  exact (hl x y hne).unique
    ⟨some_mem_insertNone.mp (hi hx),some_mem_insertNone.mp (hi hy)⟩
    ⟨some_mem_insertNone.mp (hj hx),some_mem_insertNone.mp (hj hy)⟩

theorem on_sheet (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i)) (hh : Fills L H)
    {S : Finset (Option V)} (ht : 1 < (eraseNone S).card) {i : I} (hi : S ⊆ insertNone (L i))
    {b t : ℕ} (hs : S.card = t) (hc : b = 2 ∨ t = 3)
    (ho : OnceIn (D i) (insertNone (L i)) b t) :
    ∃! p : Class V I × Finset (Option V), combine D H p.1 p.2 ∧ p.2.card = b ∧ S ⊆ p.2 := by
  obtain ⟨⟨a,B⟩,⟨ha,hb,hsub⟩,hu⟩ := ho S hs hi
  refine ⟨(includeLabel i a,B),⟨.inr (.inl ⟨i,a,rfl,ha⟩),hb,hsub⟩,?_⟩
  rintro ⟨k,C⟩ ⟨hk,hcB,hinc⟩
  change combine D H k C at hk
  change S ⊆ C at hinc
  change C.card = b at hcB
  rcases hk with ⟨c,rfl,rfl⟩ | ⟨j,r,rfl,hr⟩ | ⟨k,rfl,hk⟩
  · have he := card_le_card (eraseNone.monotone hinc)
    rw [eraseNone_insertNone,card_singleton] at he
    exact (not_lt_of_ge he ht).elim
  · have he := forced_line hl ht (hinc.trans ((hd j).support _ _ hr).2) hi
    subst j
    exact congrArg (fun p : Label V × Finset (Option V) => (includeLabel i p.1,p.2))
      (hu (r,C) ⟨hr,hcB,hinc⟩)
  · rcases hc with rfl | rfl
    · have := hh.size _ _ hk
      omega
    · exact (hh.excludes _ _ hk _ hs hinc ⟨i,hi⟩).elim

/-- All pairs, including the common center pairs, occur exactly once as pairs. -/
theorem pairs {L : I → Finset V} {D : Sheets V I} {H : Completion V I}
    (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i)) (hh : Fills L H) :
    Once (combine D H) 2 2 := by
  classical
  intro S hs
  by_cases h : none ∈ S
  · have hc : (eraseNone S).card = 1 := by rw [card_eraseNone_of_mem h,hs]
    obtain ⟨c,he⟩ := card_eq_one.mp hc
    have se : S = insertNone {c} := by rw [← he,insertNone_eraseNone,insert_eq_of_mem h]
    subst S
    refine ⟨(.inl c,insertNone {c}),⟨.inl ⟨c,rfl,rfl⟩,hs,Subset.rfl⟩,?_⟩
    rintro ⟨k,C⟩ ⟨hk,hc,hsub⟩
    change combine D H k C at hk
    change C.card = 2 at hc
    have he : insertNone {c} = C := eq_of_subset_of_card_le hsub (le_of_eq (hc.trans hs.symm))
    subst C
    rcases hk with ⟨z,rfl,he⟩ | ⟨i,a,rfl,ha⟩ | ⟨k,rfl,hk⟩
    · have he' : c = z := singleton_injective (insertNone.injective he)
      rw [he']
    · rw [infinity_pair (hd i) a c ha]
      rfl
    · exact absurd (hh.size _ _ hk) (by simp)
  · have he : (eraseNone S).card = 2 := by rw [card_eraseNone_of_notMem h,hs]
    obtain ⟨x,y,hxy,hs'⟩ := card_eq_two.mp he
    obtain ⟨i,⟨hx,hy⟩,_⟩ := hl x y hxy
    have hi : S ⊆ insertNone (L i) := by
      intro a ha
      cases a with
      | none => exact none_mem_insertNone
      | some z =>
        have hz := mem_eraseNone.mpr ha
        rw [hs',mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact some_mem_insertNone.mpr hx
        · exact some_mem_insertNone.mpr hy
    exact on_sheet hl hd hh (by omega) hi hs (.inl rfl) (hd i).pairs

/-- Triples on a line and mixed triples give disjoint and exhaustive cases. -/
theorem triples {L : I → Finset V} {D : Sheets V I} {H : Completion V I}
    (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i)) (hh : Fills L H) :
    Once (combine D H) 4 3 := by
  intro S hs
  by_cases h : OnLine L S
  · obtain ⟨i,hi⟩ := h
    have ht : 1 < (eraseNone S).card := by
      by_cases hh : none ∈ S
      · rw [card_eraseNone_of_mem hh,hs]; decide
      · rw [card_eraseNone_of_notMem hh,hs]; decide
    exact on_sheet hl hd hh ht hi hs (.inr rfl) (hd i).quads
  obtain ⟨⟨k,B⟩,⟨hk,hsub⟩,hu⟩ := hh.incidence S hs h
  refine ⟨(.inr k,B),⟨.inr (.inr ⟨k,rfl,hk⟩),hh.size _ _ hk,hsub⟩,?_⟩
  rintro ⟨a,C⟩ ⟨ha,hc,hi⟩
  change combine D H a C at ha
  change C.card = 4 at hc
  change S ⊆ C at hi
  rcases ha with ⟨c,rfl,rfl⟩ | ⟨i,j,rfl,hj⟩ | ⟨l,rfl,hl⟩
  · simp at hc
  · exact (h ⟨i,hi.trans ((hd i).support _ _ hj).2⟩).elim
  · exact congrArg (fun p : Extra I × Finset (Option V) => (Sum.inr (α := V) p.1,p.2))
      (hu (l,C) ⟨hl,hi⟩)

/-- Combined incidence with common pairs identified and all labels retained. -/
theorem resolution {L : I → Finset V} {D : Sheets V I} {H : Completion V I}
    (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i)) (hh : Fills L H) :
    Resolves (combine D H) := by
  refine ⟨?_,rows hl hd hh,triples hl hd hh,pairs hl hd hh⟩
  rintro _ _ (⟨c,rfl,rfl⟩ | ⟨i,j,rfl,hj⟩ | ⟨k,rfl,hk⟩)
  · simp
  · exact (hd i).size _ _ hj
  · exact .inl (hh.size _ _ hk)

/-- For nine-point lines only the mixed completion remains to be supplied. -/
theorem assemble {L : I → Finset V} (hl : UniqueLine L) (hc : ∀ i, (L i).card = 9)
    {H : Completion V I} (hh : Fills L H) :
    ∃ A : Table (Option V) (Class V I), Resolves A := by
  choose D hd using fun i => sheet (L i) (hc i)
  exact ⟨_,resolution hl hd hh⟩

end ParticleLoss.LineGlue
