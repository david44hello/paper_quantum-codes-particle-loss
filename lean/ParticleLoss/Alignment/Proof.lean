/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Alignment.Model
public import ParticleLoss.Relabel.Statements
import Mathlib.Tactic

/-! # Relabelling points and rows around a four-point subsystem -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Alignment
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.FourDesigns
variable {V W I J X R : Type} {v : ℕ}

theorem move_closed (e : V ↪ W) (f : I ↪ J) (D : Table V I) (A : Table W J)
    (hi : ∀ i B, D i B → A (f i) (B.map e)) {S : Finset V} {T : Finset I}
    (h : ClosedRows D S T) : ClosedRows A (S.map e) (T.map f) := by
  intro j hj y hy
  obtain ⟨i,hit,rfl⟩ := mem_map.mp hj
  obtain ⟨x,hxs,rfl⟩ := mem_map.mp hy
  obtain ⟨B,hb,hx,hs⟩ := h i hit x hxs
  exact ⟨_,hi i B hb,mem_map.mpr ⟨x,hx,rfl⟩,map_subset_map.mpr hs⟩

/-- Alignment passes to any larger table containing the given rows and blocks. -/
theorem embed {V W I J : Type} (e : V ↪ W) (f : I ↪ J) (D : Table V I) (A : Table W J)
    (h : Aligned D) (hi : ∀ i B, D i B → A (f i) (B.map e)) : Aligned A := by
  obtain ⟨S,T,hs,ht,hc⟩ := h
  exact ⟨_,_,(card_map e).trans hs,(card_map f).trans ht,move_closed e f D A hi hc⟩

theorem kept (e : V ≃ W) (f : I ≃ J) (D : Table V I) (i : I) (B : Finset V)
    (h : D i B) : transport e f D (f i) (B.map e.toEmbedding) := by
  change D (f.symm (f i)) (e.symm.finsetCongr (e.finsetCongr B))
  rw [f.symm_apply_apply]
  have he : e.symm.finsetCongr (e.finsetCongr B) = B := by
    ext x
    simp only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  rwa [he]

/-- A finite aligned resolution gives a seed on the standard point set. -/
theorem seed_of {V I : Type} [Fintype V] [Fintype I] {v : ℕ} (D : Table V I)
    (h : Resolves D) (ha : Aligned D) (hc : Fintype.card V = v) : Seed v := by
  let e : V ≃ Fin v := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  let f := Fintype.equivFin I
  exact ⟨_,_,(Relabel.finite _).mp (Relabel.rename e f D h),
    embed e.toEmbedding f.toEmbedding D _ ha (kept e f D)⟩

/-- Move a specified four-set to the first four positions. -/
theorem split_four {V X : Type} [Fintype V] [Fintype X] (S : Finset V)
    (hs : S.card = 4) (hc : Fintype.card V = Fintype.card X + 4) :
    ∃ e : V ≃ Fin 4 ⊕ X, S.map e.toEmbedding = firstFour X := by
  classical
  let g := Equiv.sumCompl (fun x => x ∈ S)
  have hleft : Fintype.card {x // x ∈ S} = 4 := by
    rw [Fintype.card_coe,hs]
  have hright : Fintype.card {x // x ∉ S} = Fintype.card X := by
    have h := Fintype.card_congr g
    rw [Fintype.card_sum,hleft] at h
    omega
  let a : {x // x ∈ S} ≃ Fin 4 := Fintype.equivOfCardEq (by rw [hleft,Fintype.card_fin])
  let b : {x // x ∉ S} ≃ X := Fintype.equivOfCardEq hright
  let e := g.symm.trans (Equiv.sumCongr a b)
  refine ⟨e,eq_of_subset_of_card_le ?_ (by simp [firstFour,hs])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  refine mem_map.mpr ⟨a ⟨x,hx⟩,mem_univ _,?_⟩
  change Sum.inl (a ⟨x,hx⟩) = e x
  simp [e,g,hx]

/-- Both the shared points and the shared rows can be put first. -/
theorem prepare {X R : Type} [Fintype X] [Fintype R] {v : ℕ}
    (h : Seed v) (hv : v = Fintype.card X + 4)
    (hr : 6*(Fintype.card R+5) = (v+1)*(v+2)) :
    ∃ D : Table (Fin 4 ⊕ X) (Fin 4 ⊕ R), Prepared D := by
  obtain ⟨k,D,hd,S,T,hs,ht,ha⟩ := h
  have hk := (Families.quartic_code (show 2 ≤ v by omega) hd).2
  obtain ⟨e,he⟩ := split_four (X := X) S hs (by rw [Fintype.card_fin,hv])
  obtain ⟨f,hf⟩ := split_four (X := R) T ht (by rw [Fintype.card_fin]; omega)
  have hh := move_closed e.toEmbedding f.toEmbedding D (transport e f D) (kept e f D) ha
  rw [he,hf] at hh
  exact ⟨_,Relabel.rename e f D ((Relabel.finite _).mpr hd),hh⟩

end ParticleLoss.Alignment
