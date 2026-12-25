/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanProduct.Model
public import ParticleLoss.Kirkman.Statements
import Mathlib.Tactic

/-! # Encoding a resolution and numbering its triples -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

theorem as_table {D : Blocks m K} (d : Uniform D 3 2) (full : Full D) :
    ∃ u : Fin K → Fin m → Finset (Fin m), Table u := by
  choose u hu using full
  have eq (k : Fin K) (x y : Fin m) : u k x = u k y ↔ x ∈ u k y :=
    ⟨fun he => he ▸ (hu k x).2,fun hx =>
      d.packing k _ _ (hu k x).1 (hu k y).1 x (hu k x).2 hx⟩
  refine ⟨u,?_,?_⟩
  · intro k x
    have hc : cell u k x = u k x := by
      ext y
      simp [cell,eq]
    rw [hc,d.size _ _ (hu k x).1]
  · intro x y ne
    obtain ⟨⟨k,B⟩,⟨hb,_,sub⟩,uniq⟩ := d.steiner {x,y} (by simp [ne])
    have eb : u k y = B := d.packing k _ _ (hu k y).1 hb y (hu k y).2 (sub (by simp))
    refine ⟨k,(eq k x y).mpr (eb.symm ▸ (show x ∈ B from sub (by simp))),?_⟩
    intro l hl
    have e : (l,u l y) = (k,B) := uniq _ ⟨(hu l y).1,d.size _ _ (hu l y).1,
      insert_subset ((eq l x y).mp hl) (singleton_subset_iff.mpr (hu l y).2)⟩
    exact congrArg Prod.fst e

theorem positions_proof {u : Fin K → Fin m → α} (h : Table u) :
    ∃ s : Fin K → Fin m → Fin 3, Separates u s := by
  have number (k : Fin K) (a : α) : ∃ g : Fin m → Fin 3,
      ∀ x y, u k x = a → u k y = a → g x = g y → x = y := by
    by_cases hit : ∃ x, u k x = a
    · obtain ⟨x,rfl⟩ := hit
      let e := (cell u k x).orderEmbOfFin (h.size k x)
      have get (y) (hy : u k y = u k x) : ∃ i, e i = y := by
        change y ∈ Set.range e
        rw [show Set.range e = (↑(cell u k x) : Set (Fin m)) from range_orderEmbOfFin _ _]
        exact mem_filter.mpr ⟨mem_univ _,hy⟩
      refine ⟨fun y => if hy : u k y = u k x then (get y hy).choose else 0,?_⟩
      intro y z hy hz he
      simp only [dite_eq_left hy,dite_eq_left hz] at he
      exact (get y hy).choose_spec.symm.trans
        ((congrArg e he).trans (get z hz).choose_spec)
    · exact ⟨fun _ => 0,fun x _ hx => (hit ⟨x,hx⟩).elim⟩
  choose g hg using number
  refine ⟨fun k x => g k (u k x) x,?_⟩
  intro k x y he hs
  change g k (u k x) x = g k (u k y) y at hs
  rw [he] at hs
  exact hg k _ x y he rfl hs

end ParticleLoss.KirkmanProduct
