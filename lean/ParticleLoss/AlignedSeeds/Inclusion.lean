/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AlignedSeeds.Model
public import ParticleLoss.Alignment.Statements
public import ParticleLoss.ResidualFactors.Statements
import Mathlib.Tactic

/-! # Two shared points preserve a four-point subsystem -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AlignedSeeds
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.Alignment
open ParticleLoss.StemGlue ParticleLoss.Tripling
variable {V R : Type} {v : ℕ}

open Function

/-- Centered copies for the two-point construction can retain any alignment. -/
theorem centered {V R : Type} [Fintype R] {v : ℕ} (S X : Finset V)
    (hS : S.card = 2) (hi : S ⊆ X) (hx : X.card = v)
    (hr : 6*(Fintype.card R+2) = (v+1)*(v+2)) (ha : Seed v) :
    ∃ D : Table V (Option R), Centered S X D ∧ Aligned D := by
  classical
  have hv : 2 ≤ v := by simpa [hS,hx] using card_le_card hi
  obtain ⟨k,D,hd,hal⟩ := ha
  have hk := (Families.quartic_code hv hd).2
  let a : Fin v ≃ ↥X := Fintype.equivOfCardEq (by simp [hx])
  let e : Fin v ↪ V := a.toEmbedding.trans (Embedding.subtype (· ∈ X))
  have he : univ.map e = X := by
    ext x
    rw [mem_map]
    refine ⟨?_,fun h => ⟨a.symm ⟨x,h⟩,mem_univ _,?_⟩⟩
    · rintro ⟨i,_,rfl⟩
      exact (a i).property
    · exact congrArg Subtype.val (a.apply_symm_apply ⟨x,h⟩)
  obtain ⟨A,_,heA⟩ := subset_map_iff.mp (show S ⊆ univ.map e by rw [he]; exact hi)
  have hA : A.card = 2 := by rwa [heA,card_map] at hS
  obtain ⟨⟨i,B⟩,hb,hc,hsub⟩ := (hd.pairs A hA).exists
  have eq : A = B := eq_of_subset_of_card_le hsub (le_of_eq (hc.trans hA.symm))
  subst B
  let b : Fin k ≃ Option R := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option]
    omega)
  let f := b.trans (Equiv.swap (b i) none)
  have hf : f i = none := Equiv.swap_apply_left _ _
  have hh := LocalTen.restrict e f.toEmbedding D ((Relabel.finite D).mpr hd)
  have hg : (fun j => j ∈ Set.range f.toEmbedding) = (fun _ => True) :=
    funext fun j => propext (iff_true_intro (f.surjective j))
  rw [he,hg] at hh
  refine ⟨_,⟨hh,⟨i,A,hb,hf,heA.symm⟩⟩,?_⟩
  exact Alignment.embed e f.toEmbedding D _ hal (fun j B hj => ⟨j,B,hj,rfl,rfl⟩)

theorem preserve (n : ℕ) (ha : Seed (12*n+10)) : Seed (36*n+26) := by
  obtain ⟨H,hH⟩ := ResidualFactors.frame n
  let X := Position n
  have hs := shared X
  have hx (i : Tripling.Group) : (piece X i).card = width n + 2 := by
    rw [piece,card_disjSum,card_map,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_fin,add_comm]
  choose D hd he using fun i => centered (stem X) (piece X i) hs.two (hs.common i)
    (hx i) (row_count n) ha
  let a : Option (Partial n) ↪ Option (Rows Tripling.Group (Partial n) (FullRow n)) :=
    ⟨StemGlue.index 0,by rintro (_ | r) (_ | s) <;> simp [StemGlue.index]⟩
  have inc (r : Option (Partial n)) (B) (hb : D 0 r B) :
      StemGlue.join D H (a r) (B.map (Embedding.refl _)) := by
    rw [map_refl]
    exact StemGlue.decompose.mpr (.inl ⟨0,r,rfl,hb⟩)
  refine seed_of _ (StemGlue.resolution hs hd hH)
    (Alignment.embed (Embedding.refl _) a (D 0) _ (he 0) inc) ?_
  change Fintype.card (Fin 2 ⊕ (Fin 3 × Fin (12*n+8))) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

/-- The two-point tripling operation preserves alignment. -/
theorem two_point {v : ℕ} (hv : v % 12 = 10) (ha : Seed v) :
    Seed (3*v-4) := by
  let n := v / 12
  have eq : v = 12*n+10 := by unfold n; omega
  rw [show 3*v-4 = 36*n+26 by omega]
  exact preserve n (eq ▸ ha)

end ParticleLoss.AlignedSeeds
