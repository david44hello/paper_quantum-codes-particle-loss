/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Bridge
public import ParticleLoss.Affine.Tables
import Mathlib.Tactic

/-! # Finite optima for three, eight and nine modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

theorem eight_modes : Realized 4 planes ∧ Optimal 8 4 15 ∧
    ∃ M : Blocks 8 7, Uniform M 2 2 ∧ Full M ∧ Attains 4 (quartic (merge planes M)) := by
  obtain ⟨d,fd,_⟩ := binary_planes
  obtain ⟨M,m,fm⟩ := matching_resolution (q := 8) (by decide) (by decide)
  have aug := add_matchings d fd m fm
  have att := (quartic_code (by decide) aug).1
  exact ⟨(realization (N := 4) (by decide) (by decide) d fd).1,
    optimal_of_attains (by decide) (by decide) att, M,m,fm,att⟩

theorem nine_modes : Realized 3 lines ∧ Optimal 9 3 5 := by
  obtain ⟨d,fd,_⟩ := ternary_lines
  have he := empty_class (by decide) d fd
  have att := (cubic_code (by decide) he.1 he.2.2).1
  exact ⟨(realization (N := 3) (by decide) (by decide) d fd).1,
    optimal_of_attains (by decide) (by decide) att⟩

theorem affine_counts (E : Design 9 3 1 4) :
    (blocks E).card = 12 ∧ (∀ k, (classBlocks E k).card = 3) ∧
    ((blocks E).card + 9 - 1)/9 = 2 ∧ 4 * 9 = Nat.choose 9 2 := by
  have tot := total_count E
  norm_num [Nat.choose] at tot
  have b : (blocks E).card = 12 := by omega
  refine ⟨b,?_,by rw [b],by decide⟩
  intro k
  have c := class_count E k
  norm_num [Nat.choose] at c
  omega

theorem three_modes : Optimal 3 3 2 := by
  let D : Blocks 3 1 := fun _ B => B = univ
  have d : Uniform D 3 2 := by
    refine ⟨?_,?_,?_⟩
    · intro k B eq
      rw [show B = univ from eq]
      simp
    · intro k B C hb hc _ _ _
      exact Eq.trans hb (Eq.symm hc)
    · intro A _
      refine ⟨(0,univ),⟨rfl,by simp,subset_univ A⟩,?_⟩
      rintro ⟨k,B⟩ ⟨hb,_,_⟩
      exact Prod.ext (Subsingleton.elim _ _) hb
  have full : Full D := fun _ i => ⟨univ,rfl,mem_univ i⟩
  have he := empty_class (by decide) d full
  exact optimal_of_attains (by decide) (by decide) (cubic_code (by decide) he.1 he.2.2).1

end ParticleLoss.Affine
