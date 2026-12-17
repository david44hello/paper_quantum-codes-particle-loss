/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Relabel.Model
public import ParticleLoss.SortedDesign.Statements
import Mathlib.Tactic

/-! # Changing names and transporting labelled occurrences -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Relabel
open Finset ParticleLoss.Families ParticleLoss.SortedDesign
variable {V W I J : Type} {q : ℕ}

theorem occurrence (e : V ≃ W) (f : I ≃ J) (D : Table V I) {b t : ℕ}
    (h : Once D b t) : Once (transport e f D) b t := by
  intro A ha
  let g : J × Finset W ≃ I × Finset V := Equiv.prodCongr f.symm e.symm.finsetCongr
  have hg (p : J × Finset W) :
      (transport e f D p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2) ↔
      (D (g p).1 (g p).2 ∧ (g p).2.card = b ∧ e.symm.finsetCongr A ⊆ (g p).2) := by
    change (D (f.symm p.1) (p.2.map e.symm.toEmbedding) ∧ p.2.card = b ∧ A ⊆ p.2) ↔
      (D (f.symm p.1) (p.2.map e.symm.toEmbedding) ∧
        (p.2.map e.symm.toEmbedding).card = b ∧ A.map e.symm.toEmbedding ⊆ p.2.map e.symm.toEmbedding)
    rw [card_map,map_subset_map]
  exact (g.existsUnique_congr hg).mpr (h _ (by rw [Equiv.finsetCongr_apply,card_map,ha]))

/-- Changing point and row names preserves every incidence condition. -/
theorem rename (e : V ≃ W) (f : I ≃ J) (D : Table V I) (h : Resolves D) :
    Resolves (transport e f D) := by
  refine ⟨?_,?_,occurrence e f D h.quads,occurrence e f D h.pairs⟩
  · intro j B hb
    have he := h.size (f.symm j) (e.symm.finsetCongr B) hb
    rwa [Equiv.finsetCongr_apply,card_map] at he
  · intro j x
    have he (B : Finset W) :
        (transport e f D j B ∧ x ∈ B) ↔
        (D (f.symm j) (e.symm.finsetCongr B) ∧ e.symm x ∈ e.symm.finsetCongr B) := by
      rw [transport,Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    exact (e.symm.finsetCongr.existsUnique_congr he).mpr (h.row _ _)

/-- The label-free definition agrees with the original finite model. -/
theorem finite {K : ℕ} (D : Blocks q K) : Resolves D ↔ Augmented D := by
  constructor
  · intro h
    exact ⟨h.size,fun i _ _ hb hc x hx hy => (h.row i x).unique ⟨hb,hx⟩ ⟨hc,hy⟩,
      fun i x => (h.row i x).exists,h.quads,h.pairs⟩
  · intro h
    refine ⟨h.size,?_,h.quads,h.pairs⟩
    intro i x
    obtain ⟨B,hb,hx⟩ := h.full i x
    exact ⟨B,⟨hb,hx⟩,fun C hc => h.packing i C B hc.1 hb x hc.2 hx⟩

/-- Any such resolution of the required order supplies a seed for
the doubling family. -/
theorem series [Fintype V] [Fintype I] (D : Table V I) (h : Resolves D)
    (hc : Fintype.card V = q) (hq : 2 ≤ q) (he : Even q) : Series q := by
  let e : V ≃ Fin q := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin q).symm)
  have ha := (finite _).mp (rename e (Fintype.equivFin I) D h)
  exact FourDesigns.iterate hq he ⟨_,_,ha⟩

end ParticleLoss.Relabel
