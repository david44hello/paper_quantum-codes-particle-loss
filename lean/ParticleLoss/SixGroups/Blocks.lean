/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixGroups.Model
import Mathlib.Tactic

/-! # Incidence after deleting points from two groups -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SixGroups
open Finset GroupDesign Hanani HananiGlue
variable {R : Type} [Field R] [Fintype R] [DecidableEq R]
omit [Fintype R] [DecidableEq R] in
theorem recover (a : Fin 5 ↪ R) {i j : Label} (ne : i ≠ j)
    {p q : R × R} (hi : entry a p i = entry a q i)
    (hj : entry a p j = entry a q j) : p = q := by
  have same (r : Fin 5) (h : p.1+a r*p.2 = q.1+a r*q.2) (eq : p.2 = q.2) : p = q := by
    rw [eq] at h
    exact Prod.ext (add_right_cancel h) eq
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact same _ hj hi
  · exact same _ hi hj
  · rename_i i j
    simp only [entry] at hi hj
    apply same i hi
    apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (a.injective.ne (show i ≠ j from fun e => ne (congrArg some e))))).mul_right_inj.mp
    linear_combination hi - hj

theorem member (S : Finset R) (a : Fin 5 ↪ R) (p : R × R) (x : Sites S) :
    x ∈ cells S a p ↔ entry a p (index S x) = x.val.2 := by
  rw [cells,mem_filter,and_iff_right (mem_univ _)]

theorem separates (S : Finset R) (a : Fin 5 ↪ R) (p : R × R)
    {x y : Sites S} (hx : x ∈ cells S a p) (hy : y ∈ cells S a p)
    (he : index S x = index S y) : x = y := by
  have e := (member _ _ _ _).mp hx
  rw [he] at e
  exact Subtype.ext (Prod.ext he (e.symm.trans ((member _ _ _ _).mp hy)))

/-- The parameter pair and the two requested coordinates lie in
the same finite square. Cancellation therefore gives existence too. -/
theorem incidence_proof (S : Finset R) (a : Fin 5 ↪ R) :
    Design (index S) (cells S a) := by
  refine ⟨fun p _ _ hx hy he => separates S a p hx hy he,?_⟩
  intro x y ne
  let f := fun p => (entry a p (index S x), entry a p (index S y))
  have hf : Function.Injective f :=
    fun _ _ h => recover a ne (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨p,hp⟩ := (Finite.injective_iff_surjective.mp hf) (x.val.2,y.val.2)
  have hx : entry a p (index S x) = x.val.2 := congrArg Prod.fst hp
  have hy : entry a p (index S y) = y.val.2 := congrArg Prod.snd hp
  refine ⟨p,⟨(member _ _ _ _).mpr hx,(member _ _ _ _).mpr hy⟩,?_⟩
  intro q hq
  exact recover a ne (((member _ _ _ _).mp hq.1).trans hx.symm)
    (((member _ _ _ _).mp hq.2).trans hy.symm)


theorem full (S : Finset R) (i : Fin 4) : keep S (some i.castSucc) = univ := by
  have ne : i.castSucc ≠ (4 : Fin 5) := by revert i; decide
  simp [keep,ne]

theorem sizes_proof (S : Finset R) (a : Fin 5 ↪ R) (p : R × R) :
    (cells S a p).card = 4 ∨ (cells S a p).card = 5 ∨ (cells S a p).card = 6 := by
  have he : ((cells S a p).image (index S)).card = (cells S a p).card :=
    card_image_iff.mpr (fun _ hx _ hy eq => separates S a p hx hy eq)
  let e : Fin 4 ↪ Label := (Fin.castLEEmb (by decide : 4 ≤ 5)).trans Function.Embedding.some
  have sub : univ.map e ⊆ (cells S a p).image (index S) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    have hk : keep S (e i) = univ := full S i
    let x : Sites S := ⟨(e i,entry a p (e i)),by simpa only [hk] using mem_univ (entry a p (e i))⟩
    exact mem_image.mpr ⟨x,(member _ _ _ _).mpr rfl,rfl⟩
  have lo := card_le_card sub
  rw [card_map,card_univ,Fintype.card_fin,he] at lo
  have hi := card_le_univ ((cells S a p).image (index S))
  rw [he] at hi
  have hg : Fintype.card Label = 6 := by simp [Label]
  omega

end ParticleLoss.SixGroups
