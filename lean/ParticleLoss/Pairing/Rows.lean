/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Pairing.Shift
import Mathlib.Tactic

/-! # Every mixed triple with distinct base points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Pairing
open Finset ParticleLoss.Families
variable {q K L : ℕ}

open scoped Classical

variable {M : Blocks q K}

theorem paired (hm : Uniform M 2 2) (hf : Full M) (e : Fin L ≃ Key M) (A : Side q)
    (ha : A.card = 2) (y : Fin q) (hy : y ∉ A) :
    ∃! p : Fin L × Side q, joined M (e p.1) A p.2 ∧ y ∈ p.2 := by
  obtain ⟨k,hk,hu⟩ := key_edge hm ha
  obtain ⟨B,hb,hby⟩ := hf k y
  have ne : A ≠ B := fun h => hy (h.symm ▸ hby)
  obtain ⟨j,hj,hju⟩ := unique_key hm hk hb ne
  refine ⟨(e.symm j,B),⟨by simpa using hj,hby⟩,?_⟩
  rintro ⟨l,C⟩ ⟨h,hc⟩
  change joined M (e l) A C at h
  have he : (e l).1 = k := hu _ h.choose
  have hg : M k C := he ▸ h.choose_spec.choose
  have eq : C = B := hm.packing _ _ _ hg hb y hc hby
  subst C
  exact Prod.ext (e.eq_symm_apply.mpr (hju _ h)) rfl

theorem paired_right (hm : Uniform M 2 2) (hf : Full M) (e : Fin L ≃ Key M) (B : Side q)
    (hb : B.card = 2) (x : Fin q) (hx : x ∉ B) :
    ∃! p : Fin L × Side q, joined M (e p.1) p.2 B ∧ x ∈ p.2 := by
  obtain ⟨k,hk,hu⟩ := key_edge hm hb
  obtain ⟨A,ha,hax⟩ := hf k x
  have ne : A ≠ B := fun h => hx (h ▸ hax)
  obtain ⟨j,hj,hju⟩ := unique_key hm ha hk ne
  refine ⟨(e.symm j,A),⟨by simpa using hj,hax⟩,?_⟩
  rintro ⟨l,C⟩ ⟨h,hc⟩
  change joined M (e l) C B at h
  have he : (e l).1 = k := hu _ h.choose_spec.choose
  have hg : M k C := he ▸ h.choose
  have eq : C = A := hm.packing _ _ _ hg ha x hc hax
  subst C
  exact Prod.ext (e.eq_symm_apply.mpr (hju _ h)) rfl

/-- All distinct edges from each row of a one-factorization can be
resolved on two copies of the points. -/
theorem shifts (hq : 2 ≤ q) (M : Blocks q K) (hm : Uniform M 2 2) (hf : Full M) :
    ∃ L, ∃ F : Cross q L, Crossed F ∧ ∀ A B,
      (∃ j, F j A B) ↔ A ≠ B ∧ ∃ k, M k A ∧ M k B := by
  let e := (Fintype.equivFin (Key M)).symm
  refine ⟨_,fun j => joined M (e j),⟨fun j _ _ => forms hm (e j),
    fun j => each_left hm hf (e j),fun j => each_right hq hm hf (e j),
    paired hm hf e,paired_right hm hf e⟩,?_⟩
  intro A B
  constructor
  · rintro ⟨j,h⟩
    exact ⟨distinct _ h,_,h.choose,h.choose_spec.choose⟩
  · rintro ⟨ne,k,ha,hb⟩
    obtain ⟨j,hj,_⟩ := unique_key hm ha hb ne
    exact ⟨e.symm j,by simpa using hj⟩

/-- The off-diagonal mixed classes exist at every even order. -/
theorem exists_cross (hq : 2 ≤ q) (he : Even q) :
    ∃ L, ∃ F : Cross q L, Crossed F := by
  obtain ⟨M,hm,hf⟩ := matching_resolution hq he
  obtain ⟨L,F,h,_⟩ := shifts hq M hm hf
  exact ⟨L,F,h⟩

end ParticleLoss.Pairing
