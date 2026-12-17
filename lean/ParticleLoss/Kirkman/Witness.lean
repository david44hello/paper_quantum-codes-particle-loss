/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Kirkman.Model
public import ParticleLoss.Affine.Bridge
public import ParticleLoss.Families.Consequences
import Mathlib.Tactic

/-! # A Kirkman system on two copies of seven points and infinity -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Kirkman
open Finset Families
variable {q K : ℕ} {α : Type} [DecidableEq α]

variable {u : Fin K → Fin q → α} {k : Fin K} {B : Finset (Fin q)}

theorem same_cell (hb : classes u k B) {x : Fin q} (hx : x ∈ B) : B = cell u k x := by
  obtain ⟨y,rfl⟩ := hb
  have he := (mem_filter.mp hx).2
  ext z
  simp [cell,he]

theorem certify_proof (h : Table u) : Uniform (classes u) 3 2 ∧ Full (classes u) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro k _ ⟨x,rfl⟩
    exact h.size k x
  · intro k B C hb hc x hx hy
    exact (same_cell hb hx).trans (same_cell hc hy).symm
  · intro A ha
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ha
    obtain ⟨k,hk,hu⟩ := h.pairs y x ne.symm
    refine ⟨(k,cell u k x),⟨⟨x,rfl⟩,h.size k x,?_⟩,?_⟩
    · simp [insert_subset_iff,cell,hk]
    · rintro ⟨l,C⟩ ⟨hc,_,hs⟩
      have he : C = cell u l x := same_cell hc (hs (by simp))
      have hy : y ∈ C := hs (by simp)
      rw [he] at hy
      have eq := hu l (mem_filter.mp hy).2
      exact Prod.ext eq (he.trans (congrArg (fun a => cell u a x) eq))
  · exact fun k x => ⟨_,⟨x,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- Each row is a translate of five triples. Each pair occurs exactly once. -/
theorem table15 : Table fifteen := by
  constructor
  · decide +kernel
  · intro x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel

theorem resolution_proof : Uniform (classes fifteen) 3 2 ∧ Full (classes fifteen) :=
  certify_proof table15

theorem all_codes_proof (hq : 3 ≤ q) {D : Blocks q K} (h : Uniform D 3 2) (hf : Full D) :
    K = (q-1)/2 ∧ Affine.Realized 3 D ∧ Attains 3 (cubic (extend D)) ∧
      Optimal q 3 ((q+1)/2) := by
  have hp : 1 ≤ q := by omega
  obtain ⟨he,_,count⟩ := empty_class hp h hf
  obtain ⟨att,eq⟩ := cubic_code hp he count
  refine ⟨by omega,(Affine.realization hq (by decide) h hf).1,att,?_⟩
  rw [← eq]
  exact optimal_of_attains hp (by decide) att

theorem fifteen_modes_proof : Affine.Realized 3 (classes fifteen) ∧
    Attains 3 (cubic (extend (classes fifteen))) ∧ Optimal 15 3 8 :=
  (all_codes_proof (by decide : 3 ≤ 15) resolution_proof.1 resolution_proof.2).2

end ParticleLoss.Kirkman
