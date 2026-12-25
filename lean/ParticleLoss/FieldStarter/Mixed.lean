/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.FirstCopy
import Mathlib.Tactic

/-! # Within the second copy and across the two copies -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {d : F}

theorem second_pairs (two : (2 : F) ≠ 0) (root : h^3 = 1) (hd : d ≠ 0) (x : F) :
    label h (some (true,x)) = label h (some (true,x+d)) ↔
      ∃ u, positive u ∧
        ((x = 2*u ∧ x+d = (-2*h)*u) ∨ (x = (-2*h)*u ∧ x+d = 2*u)) := by
  constructor
  · intro eq
    have hn : x+d ≠ x := by simpa using hd
    obtain ⟨u,hp,hx⟩ := options two root (nonzero_origin h true true hd eq)
    have hy := (mixed_second two root hp).mp (eq.symm.trans (second two root hp hx))
    refine ⟨u,hp,?_⟩
    rcases hx with e | e <;> rcases hy with f | f
    · exact (hn (f.trans e.symm)).elim
    · exact Or.inl ⟨e,f⟩
    · exact Or.inr ⟨e,f⟩
    · exact (hn (f.trans e.symm)).elim
  · rintro ⟨u,hp,⟨hx,hy⟩ | ⟨hx,hy⟩⟩
    · exact (second two root hp (Or.inl hx)).trans (second two root hp (Or.inr hy)).symm
    · exact (second two root hp (Or.inr hx)).trans (second two root hp (Or.inl hy)).symm

theorem second_unique (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (hd : d ≠ 0) :
    ∃! x, label h (some (true,x)) = label h (some (true,x+d)) := by
  have hk := sub_ne_zero.mpr (sep two root ne).symm
  exact signed_origin hd hk positive (fun _ hu => flips two hu)
    (fun u => 2*u) (fun u => (-2*h)*u) (fun u => (-2*h)*u) (fun u => 2*u)
    (fun u => by ring) (fun u => by ring) _ (second_pairs two root hd)

theorem cross_pairs (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (hd : d ≠ 0) (x : F) :
    label h (some (false,x)) = label h (some (true,x+d)) ↔
      ∃ u, positive u ∧ ((x = (1-h)*u ∧ x+d = 2*u) ∨ (x = (1-h)*u ∧ x+d = (-2*h)*u)) := by
  constructor
  · intro eq
    have hx := nonzero_origin h false true hd eq
    have hy : x+d ≠ 0 := fun e =>
      hx ((zero_iff h false x).mp (eq.trans ((zero_iff h true _).mpr e)))
    obtain ⟨u,hp,f⟩ := options two root hy
    have e := (mixed_first ne hp).mp (eq.trans (second two root hp f))
    exact ⟨u,hp, f.imp (fun hv => ⟨e,hv⟩) (fun hv => ⟨e,hv⟩)⟩
  · rintro ⟨u,hp,⟨hx,hy⟩ | ⟨hx,hy⟩⟩
    · exact ((mixed_first ne hp).mpr hx).trans (second two root hp (Or.inl hy)).symm
    · exact ((mixed_first ne hp).mpr hx).trans (second two root hp (Or.inr hy)).symm

theorem cross_zero (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) :
    ∃! x, label h (some (false,x)) = label h (some (true,x)) := by
  refine ⟨0,by simp [label],?_⟩
  intro x eq
  by_contra hx
  obtain ⟨u,hp,f⟩ := options two root hx
  have e := (mixed_first ne hp).mp (eq.trans (second two root hp f))
  apply mul_ne_zero (plus_ne root ne) (positive_ne hp)
  rcases f with g | g
  · linear_combination e - g
  · linear_combination g - e

theorem cross_unique (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (d : F) :
    ∃! x, label h (some (false,x)) = label h (some (true,x+d)) := by
  by_cases hd : d = 0
  · simpa only [hd, add_zero] using cross_zero two root ne
  exact signed_origin hd (plus_ne root ne) positive (fun _ hu => flips two hu)
    (fun u => (1-h)*u) (fun u => 2*u) (fun u => (1-h)*u) (fun u => (-2*h)*u)
    (fun u => by ring) (fun u => by ring) _ (cross_pairs two root ne hd)

end ParticleLoss.FieldStarter
