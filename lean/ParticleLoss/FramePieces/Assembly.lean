/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FramePieces.Embedding
import Mathlib.Tactic

/-! # Assembling frames over a group-divisible design -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FramePieces
open Finset Starter KirkmanGlue GroupDesign HananiFrame
variable {X Y G K I : Type}
theorem assemble_proof {g : X → G} {B : I → Finset X} (h : Design g B)
    (s : Y → X) {D : I → Rows Y} (hd : ∀ j, Piece s (fun y => s y ∈ B j) (D j)) :
    Frame (fun y => g (s y)) (join D) := by
  constructor
  · rintro i C ⟨j,hb⟩
    exact (hd j).size i C hb
  · rintro i C ⟨j,hb⟩ (_|⟨b,x⟩) hx
    · exact (((hd j).support i C hb).2 _ hx).1
    obtain ⟨hi,hs⟩ := (hd j).support i C hb
    obtain ⟨hm,ne⟩ := hs _ hx
    exact fun eq => ne (h.separate j (s x) (s i) hm hi eq)
  · rintro i (_ | ⟨b,x⟩) ho
    · exact (show False from ho).elim
    change g (s x) ≠ g (s i) at ho
    obtain ⟨j,⟨hx,hi⟩,hu⟩ := h.cross (s x) (s i) ho
    obtain ⟨C,⟨hc,hm⟩,only⟩ := (hd j).row i (some (b,x)) hi hx (fun e => ho (congrArg g e))
    refine ⟨C,⟨⟨j,hc⟩,hm⟩,?_⟩
    rintro E ⟨⟨k,he⟩,he'⟩
    obtain ⟨hi',hs'⟩ := (hd k).support i E he
    obtain rfl := hu k ⟨(hs' _ he').1,hi'⟩
    exact only E ⟨he,he'⟩
  · rintro i C ⟨j,hb⟩ b c x y hx hy eq
    have hs := ((hd j).support i C hb).2
    exact (hd j).distinct _ _ hb b c x y hx hy
      (h.separate j _ _ (hs _ hx).1 (hs _ hy).1 eq)
  · intro b c x y ne
    obtain ⟨j,⟨hx,hy⟩,hu⟩ := h.cross (s x) (s y) ne
    obtain ⟨p,⟨hp,h₁,h₂⟩,only⟩ := (hd j).cross b c x y hx hy (fun e => ne (congrArg g e))
    refine ⟨p,⟨⟨j,hp⟩,h₁,h₂⟩,?_⟩
    rintro q ⟨⟨k,hq⟩,h₃,h₄⟩
    have hs := ((hd k).support _ _ hq).2
    obtain rfl := hu k ⟨(hs _ h₃).1,(hs _ h₄).1⟩
    exact only q ⟨hq,h₃,h₄⟩

theorem complete {s : Y → K} {D : Rows Y} (h : Piece s (fun _ => True) D) :
    Frame s D := by
  refine ⟨h.size,fun i B hb x hx => ((h.support i B hb).2 x hx).2,?_,h.distinct,
    fun b c x y ne => h.cross b c x y trivial trivial ne⟩
  rintro i (_ | ⟨b,x⟩) ho
  · exact (show False from ho).elim
  · exact h.row i _ trivial trivial ho

theorem rename {X Y : Type} (e : X ≃ Y) (h : Small X) : Small Y := by
  obtain ⟨D,hd⟩ := h
  let f := e.prodCongr (Equiv.refl (Fin 3))
  exact ⟨_,complete (place_proof (s := Prod.fst) (P := fun _ => True) f.toEmbedding
    (fun y => iff_true_intro (f.surjective y) |>.symm)
    (fun x y => e.injective.eq_iff) hd)⟩

end ParticleLoss.FramePieces
