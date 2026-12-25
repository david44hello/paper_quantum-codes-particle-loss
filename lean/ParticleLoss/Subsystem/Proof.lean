/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Subsystem.Model
public import ParticleLoss.Alignment.Statements
public import ParticleLoss.Ten.Statements
import Mathlib.Tactic

/-! # Moving the embedded resolution to the shared positions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Subsystem
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.FourDesigns
open ParticleLoss.Alignment (ClosedRows Seed)
variable {V W I J X R : Type} {s t v w : ℕ}

/-- Resolutions on arbitrary finite types supply a pair of orders. -/
theorem of_within {V W I J : Type} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
    {s v : ℕ} (C : Table V I) (D : Table W J)
    (hc : Resolves C) (hd : Resolves D) (hi : Within C D)
    (hs : Fintype.card V = s) (hv : Fintype.card W = v) : Extension s v := by
  let a : V ≃ Fin s := Fintype.equivOfCardEq (by rw [hs,Fintype.card_fin])
  let b := Fintype.equivFin I
  let c : W ≃ Fin v := Fintype.equivOfCardEq (by rw [hv,Fintype.card_fin])
  let d := Fintype.equivFin J
  obtain ⟨e,f,hi⟩ := hi
  refine ⟨_,_,_,_,(Relabel.finite _).mp (Relabel.rename a b C hc),
    (Relabel.finite _).mp (Relabel.rename c d D hd),
    (a.symm.toEmbedding.trans e).trans c.toEmbedding,
    (b.symm.toEmbedding.trans f).trans d.toEmbedding,?_⟩
  intro i B hb
  have h := Alignment.kept c d D _ _ (hi (b.symm i) (B.map a.symm.toEmbedding) hb)
  rw [map_map,map_map] at h
  exact h

/-- An embedded augmented resolution gives closed rows in the larger one. -/
theorem closed {s v : ℕ} (hs : 2 ≤ s) (h : Extension s v) :
    ∃ k, ∃ D : Blocks v k, Augmented D ∧ ∃ S : Finset (Fin v), ∃ T : Finset (Fin k),
      S.card = s ∧ 6*(T.card+1) = (s+1)*(s+2) ∧ ClosedRows D S T := by
  obtain ⟨t,k,C,D,hc,hd,e,f,hi⟩ := h
  have h0 : ClosedRows C univ univ := by
    intro i _ x _
    obtain ⟨B,hb,hx⟩ := hc.full i x
    exact ⟨B,hb,hx,subset_univ _⟩
  refine ⟨k,D,hd,univ.map e,univ.map f,by simp,?_,Alignment.move_closed e f C D hi h0⟩
  simpa only [card_map,card_univ,Fintype.card_fin] using (quartic_code hs hc).2

/-- Move a marked subset of any cardinality to the left summand. -/
theorem split_set {V X : Type} [Fintype V] [Fintype X] {s : ℕ} (S : Finset V)
    (hs : S.card = s) (hc : Fintype.card V = Fintype.card X + s) :
    ∃ e : V ≃ Fin s ⊕ X, S.map e.toEmbedding = first s X := by
  classical
  let g := Equiv.sumCompl (fun x => x ∈ S)
  have hleft : Fintype.card {x // x ∈ S} = s := by
    rw [Fintype.card_coe,hs]
  have hright : Fintype.card {x // x ∉ S} = Fintype.card X := by
    have h := Fintype.card_congr g
    rw [Fintype.card_sum,hleft] at h
    omega
  let a : {x // x ∈ S} ≃ Fin s := Fintype.equivOfCardEq (by rw [hleft,Fintype.card_fin])
  let b : {x // x ∉ S} ≃ X := Fintype.equivOfCardEq hright
  let e := g.symm.trans (Equiv.sumCongr a b)
  refine ⟨e,eq_of_subset_of_card_le ?_ (by simp [first,hs])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  refine mem_map.mpr ⟨a ⟨x,hx⟩,mem_univ _,?_⟩
  change Sum.inl (a ⟨x,hx⟩) = e x
  simp [e,g,hx]

/-- A prepared copy places the embedded points and their rows first. -/
theorem prepare {X R : Type} [Fintype X] [Fintype R] {s v : ℕ}
    (h : Extension s v) (hs : 2 ≤ s) (hv : v = Fintype.card X + s)
    (hr : 6*Fintype.card R + (s+1)*(s+2) = (v+1)*(v+2)) :
    ∃ t, 6*(t+1) = (s+1)*(s+2) ∧
      ∃ D : Table (Fin s ⊕ X) (Fin t ⊕ R), Ready D := by
  obtain ⟨k,D,hd,S,T,hS,hT,hc⟩ := closed hs h
  have hk := (quartic_code (show 2 ≤ v by omega) hd).2
  obtain ⟨e,he⟩ := split_set (X := X) S hS (by rw [Fintype.card_fin,hv])
  obtain ⟨f,hf⟩ := split_set (X := R) T rfl (by rw [Fintype.card_fin]; omega)
  have hh := Alignment.move_closed e.toEmbedding f.toEmbedding D (transport e f D)
    (Alignment.kept e f D) hc
  rw [he,hf] at hh
  exact ⟨_,hT,_,Relabel.rename e f D ((Relabel.finite _).mpr hd),hh⟩

/-- An arbitrary resolution on at least two points contains the single pair. -/
theorem pair {v : ℕ} (hv : 2 ≤ v) (ha : Aug v) : Extension 2 v := by
  obtain ⟨k,D,hd⟩ := ha
  let e := Fin.castLEEmb hv
  have hs : (univ.map e).card = 2 := by simp
  obtain ⟨⟨i,B⟩,hb,hc,hi⟩ := (hd.pairs _ hs).exists
  have he : univ.map e = B := eq_of_subset_of_card_le hi (le_of_eq (hc.trans hs.symm))
  let c : Fin 1 → Fin 2 → ℕ := fun _ _ => 0
  have good : Augmented (Ten.classes c) := by
    unfold c
    apply Ten.certify <;> decide +kernel
  let f : Fin 1 ↪ Fin k := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨_,_,_,_,good,hd,e,f,?_⟩
  rintro j _ ⟨x,rfl⟩
  have ha : Ten.cell c j x = univ := by simp [Ten.cell,c]
  rw [ha,he]
  exact hb

end ParticleLoss.Subsystem
