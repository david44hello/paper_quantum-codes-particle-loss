/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Occupation.Basis
import Mathlib.Tactic

/-! # The ranges meeting a selected set of modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Occupation
open Finset Matrix ParticleLoss.Boson ParticleLoss.Number
open scoped ComplexConjugate ComplexOrder
variable {q n : ℕ}

/-- The joint range is exactly the span of occupation vectors meeting S. -/
theorem joint_span (b : Module.Basis (Fin q) ℂ (Sector q 1)) (S : Finset (Fin q)) (n : ℕ) :
    joint b S n = Submodule.span ℂ
      (Set.range fun s : {s : Occ q (n+1) // meets S s} => word b (n+1) s.val) := by
  let U := Submodule.span ℂ
    (Set.range fun s : {s : Occ q (n+1) // meets S s} => word b (n+1) s.val)
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rw [creation_range]
    apply build_from_words b i (word_span b n) U
    intro s
    exact Submodule.subset_span ⟨⟨Sym.cons i s, i, hi, Sym.mem_cons_self i s⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,i,hi,hs⟩,rfl⟩
    obtain ⟨t,rfl⟩ := Sym.exists_cons_of_mem hs
    change word b (n+1) (Sym.cons i t) ∈ joint b S n
    rw [word_cons, joint]
    apply Submodule.mem_iSup_of_mem i
    apply Submodule.mem_iSup_of_mem hi
    rw [creation_range]
    exact ⟨word b n t,rfl⟩

/-- Forgetting the subtype labels identifies occupations on the remaining
modes with precisely the occupations avoiding the chosen set. -/
def avoid (S : Finset (Fin q)) (n : ℕ) :
    Sym {i : Fin q // i ∉ S} n ≃ {s : Occ q n // ¬meets S s} := by
  let f : Sym {i : Fin q // i ∉ S} n → {s : Occ q n // ¬meets S s} := fun u =>
    ⟨u.map Subtype.val, by
      rintro ⟨i,hi,h⟩
      obtain ⟨j,_,rfl⟩ := Sym.mem_map.mp h
      exact j.property hi⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Sym.map_injective Subtype.val_injective n (congrArg Subtype.val h)
  · rintro ⟨s,hs⟩
    let g : {i : Fin q // i ∈ s} → {i : Fin q // i ∉ S} :=
      fun i => ⟨i.val, fun hi => hs ⟨i.val,hi,i.property⟩⟩
    refine ⟨s.attach.map g, Subtype.ext ?_⟩
    change (s.attach.map g).map Subtype.val = s
    rw [Sym.map_map]
    exact Sym.attach_map_coe s

/-- Count occupations by excluding those which miss all selected modes. -/
theorem count_meeting (S : Finset (Fin q)) (n : ℕ) :
    Nat.card {s : Occ q n // meets S s} =
      (q+n-1).choose n - (q-S.card+n-1).choose n := by
  classical
  have ha := Fintype.card_congr (avoid S n)
  have hcard : Fintype.card {i : Fin q // i ∈ S} = S.card := Fintype.card_coe S
  rw [Sym.card_sym_eq_choose, Fintype.card_subtype_compl (fun i => i ∈ S),
    hcard, Fintype.card_fin, Fintype.card_subtype_compl (meets S), sector_card] at ha
  rw [Nat.card_eq_fintype_card, ha]
  have hle := Fintype.card_le_of_injective
    (fun s : {s : Occ q n // meets S s} => s.val) Subtype.val_injective
  rw [sector_card] at hle
  omega

/-- The exact dimension of the joint span for any set of basis modes. -/
theorem joint_dimension (b : Module.Basis (Fin q) ℂ (Sector q 1)) (S : Finset (Fin q)) (n : ℕ) :
    Module.finrank ℂ (joint b S n) =
      (q+(n+1)-1).choose (n+1) - (q-S.card+(n+1)-1).choose (n+1) := by
  classical
  have hi := (sector_basis b (n+1)).1.comp
    (fun s : {s : Occ q (n+1) // meets S s} => s.val) Subtype.val_injective
  rw [joint_span, ← count_meeting, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card hi

end ParticleLoss.Occupation
