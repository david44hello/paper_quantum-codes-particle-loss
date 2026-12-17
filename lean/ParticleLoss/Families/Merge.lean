/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Degrees
import Mathlib.Tactic

/-! # Augmenting a resolvable quadruple system with matchings -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K} {M : Blocks q L}

theorem steiner_map {b t : ℕ} (h : Steiner D b t) (f : Fin K → Fin L)
    (spec : ∀ (j : Fin L) (B : Finset (Fin q)), B.card = b → (M j B ↔ ∃ k, f k = j ∧ D k B)) :
    Steiner M b t := by
  intro A hA
  obtain ⟨⟨k,B⟩,⟨hb,hc,hs⟩,hu⟩ := h A hA
  refine ⟨(f k,B),⟨(spec _ _ hc).mpr ⟨k,rfl,hb⟩,hc,hs⟩,?_⟩
  rintro ⟨j,C⟩ ⟨hm,hcc,ha⟩
  obtain ⟨l,rfl,hl⟩ := (spec j C hcc).mp hm
  have eq : (l,C) = (k,B) := hu (l,C) ⟨hl,hcc,ha⟩
  exact congrArg (fun p : Fin K × Finset (Fin q) => (f p.1,p.2)) eq

theorem add_matchings (d : Uniform D 4 3) (fd : Full D)
    (m : Uniform M 2 2) (fm : Full M) : Augmented (merge D M) := by
  let e : Fin K ⊕ Fin L ≃ Fin (K+L) := finSumFinEquiv
  have left (a : Fin K) : merge D M (e (.inl a)) = D a := by
    simp [merge,e]
  have right (a : Fin L) : merge D M (e (.inr a)) = M a := by
    simp [merge,e]
  constructor
  · intro k B h
    obtain ⟨a|a,rfl⟩ := e.surjective k
    · rw [left] at h
      exact Or.inl (d.size a B h)
    · rw [right] at h
      exact Or.inr (m.size a B h)
  · intro k B C
    obtain ⟨a|a,rfl⟩ := e.surjective k
    · rw [left]
      exact d.packing a B C
    · rw [right]
      exact m.packing a B C
  · intro k i
    obtain ⟨a|a,rfl⟩ := e.surjective k
    · rw [left]
      exact fd a i
    · rw [right]
      exact fm a i
  · apply steiner_map d.steiner (fun k => e (.inl k))
    intro j B hc
    constructor
    · intro h
      obtain ⟨a|a,rfl⟩ := e.surjective j
      · rw [left] at h
        exact ⟨a,rfl,h⟩
      · rw [right] at h
        have := m.size a B h
        omega
    · rintro ⟨k,rfl,h⟩
      rwa [left]
  · apply steiner_map m.steiner (fun k => e (.inr k))
    intro j B hc
    constructor
    · intro h
      obtain ⟨a|a,rfl⟩ := e.surjective j
      · rw [left] at h
        have := d.size a B h
        omega
      · rw [right] at h
        exact ⟨a,rfl,h⟩
    · rintro ⟨k,rfl,h⟩
      rwa [right]

end ParticleLoss.Families
