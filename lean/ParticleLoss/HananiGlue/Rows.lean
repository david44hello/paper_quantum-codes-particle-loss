/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiGlue.Model
import Mathlib.Tactic

/-! # Packing and omissions in the joined rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiGlue
open Finset Hanani KirkmanGlue Starter GroupDesign HananiFrame HananiLocal
variable {X G I : Type} [Fintype X] [DecidableEq G]
variable {g : X → G} {F : Rows X} {A : G → Classes X}
theorem in_group (a : G) (b : Bool) (i : X) :
    within (fiber g a) (some (b,i)) ↔ g i = a := by simp [within,fiber]

theorem label {a : G} (ha : Aligned (fiber g a) (A a)) {i : X}
    {B : Finset (Point X)} (hb : A a (some i) B) : g i = a := by
  simpa [fiber] using (ha.support _ _ hb).1

theorem complement (i : X) (x : Point X) :
    outside g i x ↔ ¬ within (fiber g (g i)) x := by
  rcases x with _ | ⟨b,j⟩ <;> simp [outside,within,fiber]

theorem local_only (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a))
    {i : X} {x : Point X} (hi : within (fiber g (g i)) x)
    {B : Finset (Point X)} (hb : combine F A (some i) B) (hx : x ∈ B) :
    A (g i) (some i) B := by
  rcases hb with ⟨a,hb⟩ | ⟨k,he,hb⟩
  · rw [label (ha a) hb]
    exact hb
  · obtain rfl := Option.some.inj he
    exact ((complement _ _).mp (hf.support _ _ hb _ hx) hi).elim

theorem frame_only (ha : ∀ a, Aligned (fiber g a) (A a))
    {i : X} {x : Point X} (ho : outside g i x)
    {B : Finset (Point X)} (hb : combine F A (some i) B) (hx : x ∈ B) :
    F i B := by
  rcases hb with ⟨a,hb⟩ | ⟨k,he,hb⟩
  · apply ((complement _ _).mp ho _).elim
    rw [label (ha a) hb]
    exact ((ha a).support _ _ hb).2 _ hx
  · obtain rfl := Option.some.inj he
    exact hb

theorem residual (ha : ∀ a, Aligned (fiber g a) (A a))
    {B : Finset (Point X)} (hb : combine F A none B)
    {b : Bool} {i : X} (hx : some (b,i) ∈ B) : A (g i) none B := by
  rcases hb with ⟨a,hb⟩ | ⟨_,he,_⟩
  · rw [(in_group _ _ _).mp (((ha a).support _ _ hb).2 _ hx)]
    exact hb
  · cases he

theorem packing_proof (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) :
    ∀ j B C, combine F A j B → combine F A j C → ∀ x, x ∈ B → x ∈ C → B = C := by
  rintro (_|i) B C hb hc x hx hy
  · rcases x with _|⟨b,i⟩
    · rcases hb with ⟨a,hb⟩ | ⟨_,he,_⟩
      · exact ((ha a).free ⟨B,hb,hx⟩).elim
      · cases he
    · exact (ha (g i)).packing none B C (residual ha hb hx) (residual ha hc hy) _ hx hy
  · by_cases hi : within (fiber g (g i)) x
    · exact (ha (g i)).packing _ B C (local_only hf ha hi hb hx) (local_only hf ha hi hc hy) x hx hy
    · have ho := (complement _ _).mpr hi
      exact (hf.row _ _ ho).unique ⟨frame_only ha ho hb hx,hx⟩ ⟨frame_only ha ho hc hy,hy⟩

theorem omission_proof (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) (i : X) :
    ∃! x, ¬ hit (combine F A) (some i) x := by
  obtain ⟨x,⟨hix,hx⟩,hu⟩ :=
    (ha (g i)).almost (some i) (by simp [fiber]) (by simp)
  refine ⟨x,?_,?_⟩
  · rintro ⟨B,hb,hm⟩
    exact hx ⟨B,local_only hf ha hix hb hm,hm⟩
  · intro y hy
    refine hu y ⟨?_,?_⟩
    · by_contra hn
      obtain ⟨B,hb,hm⟩ := (hf.row i y ((complement i y).mpr hn)).exists
      exact hy ⟨B,.inr ⟨i,rfl,hb⟩,hm⟩
    · rintro ⟨B,hb,hm⟩
      exact hy ⟨B,.inl ⟨g i,hb⟩,hm⟩

end ParticleLoss.HananiGlue
