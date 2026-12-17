/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiLocal.Finite
import Mathlib.Tactic

/-! # Relabelling points, triples and the residual row -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiLocal
open Finset Families Hanani KirkmanGlue Starter
variable {V W I J X : Type} {q K : ℕ} {D : Blocks q K} {r : Fin K}
theorem hit_push (e : V ↪ W) (f : I ↪ J) (A : System V I) (i : I) (x : V) :
    hit (push e f A) (f i) (e x) ↔ hit A i x := by
  constructor
  · rintro ⟨_,⟨j,B,hb,he,rfl⟩,hx⟩
    obtain rfl := f.injective he
    exact ⟨B,hb,(mem_map' e).mp hx⟩
  · rintro ⟨B,hb,hx⟩
    exact ⟨B.map e,⟨i,B,hb,rfl,rfl⟩,(mem_map' e).mpr hx⟩

theorem move_proof (e : V ↪ W) (f : I ↪ J) {A : System V I} {s : I}
    (h : Near A (fun _ => True) (fun _ => True) s) :
    Near (push e f A) (· ∈ Set.range e) (· ∈ Set.range f) (f s) := by
  constructor
  · rintro _ _ ⟨i,B,_,rfl,rfl⟩
    refine ⟨⟨i,rfl⟩,?_⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact ⟨y,rfl⟩
  · rintro _ _ ⟨i,B,hB,rfl,rfl⟩
    rw [card_map,h.size _ _ hB]
  · rintro _ _ _ ⟨i,B,hb,rfl,rfl⟩ ⟨j,C,hc,he,rfl⟩ x hx hy
    obtain rfl := f.injective he
    obtain ⟨y,hyB,rfl⟩ := mem_map.mp hx
    exact congrArg (map e) (h.packing _ B C hb hc y hyB ((mem_map' e).mp hy))
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hne
    obtain ⟨⟨i,B⟩,⟨hb,hx,hy⟩,hu⟩ := h.pair x y trivial trivial (fun eq => hne (congrArg e eq))
    refine ⟨(f i,B.map e),⟨⟨i,B,hb,rfl,rfl⟩,(mem_map' e).mpr hx,(mem_map' e).mpr hy⟩,?_⟩
    rintro ⟨j,C⟩ ⟨⟨l,F,ha,hj,hc⟩,h₁,h₂⟩
    change f l = j at hj
    change F.map e = C at hc
    subst j C
    have he := hu (l,F) ⟨ha,(mem_map' e).mp h₁,(mem_map' e).mp h₂⟩
    exact congrArg (fun p : I × Finset V => (f p.1,p.2.map e)) he
  · rintro _ ⟨i,rfl⟩ hne
    obtain ⟨x,⟨_,hx⟩,hu⟩ := h.almost i trivial (fun he => hne (congrArg f he))
    refine ⟨e x,⟨⟨x,rfl⟩,mt (hit_push e f A i x).mp hx⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    exact congrArg e (hu y ⟨trivial,mt (hit_push e f A i y).mpr hy⟩)

theorem finish_proof [Fintype X] {A : Classes X}
    (h : Near A (fun _ => True) (fun _ => True) none) :
    Present (2*Fintype.card X+1) := by
  let e := (pointIndex X).symm
  let f := Fintype.equivFin (Option X)
  refine ⟨_,push e.toEmbedding f.toEmbedding A,f none,(finite_iff_proof _ _).mpr ⟨?_,?_⟩⟩
  · have he : (· ∈ Set.range e.toEmbedding) = (fun _ => True) :=
      funext fun x => propext (iff_true_intro (e.surjective x))
    have hf : (· ∈ Set.range f.toEmbedding) = (fun _ => True) :=
      funext fun i => propext (iff_true_intro (f.surjective i))
    have h' := move_proof e.toEmbedding f.toEmbedding h
    rw [he,hf] at h'
    exact h'
  · rw [Fintype.card_option]
    omega

end ParticleLoss.HananiLocal
