/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.StemGlue.Rows
import Mathlib.Tactic

/-! # Inside and outside occurrences across pieces -/
@[expose] public section
noncomputable section

namespace ParticleLoss.StemGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen ParticleLoss.FourDesigns
variable {V I R J : Type} {v : ℕ}

variable {S : Finset V} {L : I → Finset V} {D : Pieces V I R} {H : Frame V I R J}

def index (i : I) : Option R → Option (Rows I R J)
  | none => none
  | some r => some (.inl (i,r))

theorem decompose {a : Option (Rows I R J)} {B : Finset V} :
    join D H a B ↔ (∃ i r, a = index i r ∧ D i r B) ∨ (∃ u, a = some u ∧ H u B) := by
  rcases a with _ | (⟨i,r⟩ | j) <;> simp [join,index,Option.exists]

theorem outside_stem (hs : Shared S L) (hd : ∀ i, Centered S (L i) (D i))
    {b t : ℕ} (hi : ∀ i, OnceIn (D i) (L i) b t) (ho : Across L H b t)
    (A : Finset V) (ha : A.card = t) (hn : ¬ A ⊆ S) :
    ∃! p : Option (Rows I R J) × Finset V, join D H p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2 := by
  by_cases h : Inside L A
  · obtain ⟨i,hsub⟩ := h
    obtain ⟨⟨r,B⟩,⟨hb,hc,hB⟩,hu⟩ := hi i A ha hsub
    refine ⟨(index i r,B),⟨decompose.mpr (.inl ⟨i,r,rfl,hb⟩),hc,hB⟩,?_⟩
    rintro ⟨a,C⟩ ⟨hC,hcC,hsubC⟩
    change join D H a C at hC
    rcases decompose.mp hC with ⟨j,s,rfl,hj⟩ | ⟨k,rfl,hk⟩
    · obtain ⟨x,hx,hxs⟩ := not_subset.mp hn
      have he := (hs.unique x hxs).unique (((hd j).support _ _ hj).2 (hsubC hx)) (hsub hx)
      subst j
      exact congrArg (fun p : Option R × Finset V => (index (J := J) i p.1,p.2))
        (hu (s,C) ⟨hj,hcC,hsubC⟩)
    · exact ((ho A ha).1 k C hk hcC hsubC ⟨i,hsub⟩).elim
  · obtain ⟨⟨k,B⟩,⟨hb,hc,hB⟩,hu⟩ := (ho A ha).2 h
    refine ⟨(some k,B),⟨decompose.mpr (.inr ⟨k,rfl,hb⟩),hc,hB⟩,?_⟩
    rintro ⟨a,C⟩ ⟨hC,hcC,hsubC⟩
    change join D H a C at hC
    rcases decompose.mp hC with ⟨i,s,rfl,hi⟩ | ⟨l,rfl,hl⟩
    · exact (h ⟨i,hsubC.trans ((hd i).support _ _ hi).2⟩).elim
    · exact congrArg (fun p : Rows I R J × Finset V => (some p.1,p.2))
        (hu (l,C) ⟨hl,hcC,hsubC⟩)

/-- The common pair is counted only once among all labelled pairs. -/
theorem pairs [Nonempty I] {S : Finset V} {L : I → Finset V} {D : Pieces V I R} {H : Frame V I R J}
    (hs : Shared S L) (hd : ∀ i, Centered S (L i) (D i)) (hh : Complete L H) :
    Once (join D H) 2 2 := by
  intro A ha
  by_cases h : A ⊆ S
  · obtain ⟨i⟩ := ‹Nonempty I›
    have he := eq_of_subset_of_card_le h (le_of_eq (hs.two.trans ha.symm))
    subst A
    refine ⟨(none,S),⟨⟨i,(hd i).center⟩,hs.two,Subset.rfl⟩,?_⟩
    rintro ⟨a,B⟩ ⟨hb,hc,hsub⟩
    change join D H a B at hb
    rcases decompose.mp hb with ⟨j,r,rfl,hj⟩ | ⟨k,rfl,hk⟩
    · have eq := ((hd j).pairs S hs.two (hs.common j)).unique
        (y₁ := (r,B)) (y₂ := (none,S)) ⟨hj,hc,hsub⟩ ⟨(hd j).center,hs.two,Subset.rfl⟩
      exact congrArg (fun p : Option R × Finset V => (index (J := J) j p.1,p.2)) eq
    · exact ((hh.pairs S hs.two).1 _ _ hk hc hsub ⟨i,hs.common i⟩).elim
  · exact outside_stem hs hd (fun i => (hd i).pairs) hh.pairs A ha h

/-- A triple on a piece picks out one piece and all other triples use the frame. -/
theorem triples {S : Finset V} {L : I → Finset V} {D : Pieces V I R} {H : Frame V I R J}
    (hs : Shared S L) (hd : ∀ i, Centered S (L i) (D i)) (hh : Complete L H) :
    Once (join D H) 4 3 := by
  intro A ha
  refine outside_stem hs hd (fun i => (hd i).quads) hh.quads A ha ?_
  intro hi
  have := card_le_card hi
  rw [hs.two,ha] at this
  omega

/-- Gluing centered copies to a frame supplies an augmented resolution. -/
theorem resolution [Nonempty I] {S : Finset V} {L : I → Finset V} {D : Pieces V I R} {H : Frame V I R J}
    (hs : Shared S L) (hd : ∀ i, Centered S (L i) (D i)) (hh : Complete L H) :
    Resolves (join D H) := by
  refine ⟨?_,partition hs hd hh,triples hs hd hh,pairs hs hd hh⟩
  intro a B hb
  rcases decompose.mp hb with ⟨i,r,_,hi⟩ | ⟨k,_,hk⟩
  · exact (hd i).size r B hi
  · exact hh.size k B hk

/-- The smaller augmented system need not come with any distinguished pair or row. -/
theorem assemble [Nonempty I] [Fintype R] {S : Finset V} {L : I → Finset V}
    (hs : Shared S L) (hx : ∀ i, (L i).card = v)
    (hr : 6*(Fintype.card R+2) = (v+1)*(v+2)) (ha : Aug v)
    {H : Frame V I R J} (hh : Complete L H) :
    ∃ A : Table V (Option (Rows I R J)), Resolves A := by
  choose D hd using fun i => copy_centered S (L i) hs.two (hs.common i) (hx i) hr ha
  exact ⟨_,resolution hs hd hh⟩

end ParticleLoss.StemGlue
