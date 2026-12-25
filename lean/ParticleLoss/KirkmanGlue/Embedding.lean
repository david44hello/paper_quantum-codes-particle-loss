/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Model
import Mathlib.Tactic

/-! # Moving a triple resolution to an arbitrary subset -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

theorem embed_proof (e : V ↪ W) (f : I ↪ J) {D : System V I}
    (h : On D (fun _ => True) (fun _ => True)) :
    On (push e f D) (· ∈ Set.range e) (· ∈ Set.range f) := by
  constructor
  · rintro _ _ ⟨i,B,_,rfl,rfl⟩
    refine ⟨⟨i,rfl⟩,?_⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact ⟨y,rfl⟩
  · rintro _ _ ⟨i,B,hB,rfl,rfl⟩
    rw [card_map,h.size _ _ hB]
  · rintro _ ⟨i,rfl⟩ _ ⟨x,rfl⟩
    obtain ⟨B,⟨hb,hx⟩,hu⟩ := h.row i trivial x trivial
    refine ⟨B.map e,⟨⟨i,B,hb,rfl,rfl⟩,(mem_map' e).mpr hx⟩,?_⟩
    rintro _ ⟨⟨j,C,hc,he,rfl⟩,hy⟩
    obtain rfl := f.injective he
    exact congrArg (map e) (hu C ⟨hc,(mem_map' e).mp hy⟩)
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hne
    obtain ⟨⟨i,B⟩,⟨hb,hx,hy⟩,hu⟩ := h.pair x y trivial trivial (fun eq => hne (congrArg e eq))
    refine ⟨(f i,B.map e),⟨⟨i,B,hb,rfl,rfl⟩,(mem_map' e).mpr hx,(mem_map' e).mpr hy⟩,?_⟩
    rintro ⟨j,C⟩ ⟨⟨l,A,ha,hj,hc⟩,h₁,h₂⟩
    change f l = j at hj
    change A.map e = C at hc
    subst j C
    have he := hu (l,A) ⟨ha,(mem_map' e).mp h₁,(mem_map' e).mp h₂⟩
    exact congrArg (fun p : I × Finset V => (f p.1,p.2.map e)) he

theorem finite_iff_proof (D : Blocks m k) :
    On D (fun _ => True) (fun _ => True) ↔ Uniform D 3 2 ∧ Full D := by
  constructor
  · intro h
    refine ⟨⟨h.size,?_,?_⟩,fun i x => (h.row i trivial x trivial).exists⟩
    · exact fun i B C hb hc x hx hy => (h.row i trivial x trivial).unique ⟨hb,hx⟩ ⟨hc,hy⟩
    · intro S hs
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hs
      obtain ⟨p,⟨hp,hx,hy⟩,hu⟩ := h.pair x y trivial trivial hne
      refine ⟨p,⟨hp,h.size _ _ hp,insert_subset hx (singleton_subset_iff.mpr hy)⟩,?_⟩
      exact fun q hq => hu q ⟨hq.1,hq.2.2 (by simp),hq.2.2 (by simp)⟩
  · rintro ⟨d,full⟩
    refine ⟨fun _ _ _ => ⟨trivial,fun _ _ => trivial⟩,d.size,?_,?_⟩
    · intro i _ x _
      obtain ⟨B,hb,hx⟩ := full i x
      exact ⟨B,⟨hb,hx⟩,fun C hc => d.packing _ _ _ hc.1 hb x hc.2 hx⟩
    · intro x y _ _ hne
      obtain ⟨p,⟨hp,_,hs⟩,hu⟩ := d.steiner {x,y} (by simp [hne])
      refine ⟨p,⟨hp,hs (by simp),hs (by simp)⟩,?_⟩
      exact fun q hq => hu q ⟨hq.1,d.size _ _ hq.1,insert_subset hq.2.1 (singleton_subset_iff.mpr hq.2.2)⟩

theorem rename (e : V ≃ W) (f : I ≃ J) {D : System V I}
    (h : On D (fun _ => True) (fun _ => True)) :
    On (push e.toEmbedding f.toEmbedding D) (fun _ => True) (fun _ => True) := by
  have he : (· ∈ Set.range e.toEmbedding) = (fun _ => True) := by
    funext x
    exact propext (iff_true_intro (e.surjective x))
  have hf : (· ∈ Set.range f.toEmbedding) = (fun _ => True) := by
    funext x
    exact propext (iff_true_intro (f.surjective x))
  rw [← he, ← hf]
  exact embed_proof _ _ h

end ParticleLoss.KirkmanGlue
