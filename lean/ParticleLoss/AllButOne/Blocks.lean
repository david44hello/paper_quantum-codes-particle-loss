/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllButOne.Model
public import ParticleLoss.OneThirtyThree.Statements
import Mathlib.Tactic

/-! # Four complete groups and two independent subsets -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllButOne
open Finset GroupDesign Hanani HananiGlue KirkmanOrders Families
open SixGroups (Label entry)
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] {n q : ℕ}
theorem member (S T : Finset R) (a : Fin 5 ↪ R) (p : R × R) (x : Sites S T) :
    x ∈ cells S T a p ↔ entry a p (index S T x) = x.val.2 := by
  rw [cells,mem_filter,and_iff_right (mem_univ _)]

theorem separates (S T : Finset R) (a : Fin 5 ↪ R) (p : R × R)
    {x y : Sites S T} (hx : x ∈ cells S T a p) (hy : y ∈ cells S T a p)
    (he : index S T x = index S T y) : x = y := by
  have e := (member _ _ _ _ _).mp hx
  rw [he] at e
  exact Subtype.ext (Prod.ext he (e.symm.trans ((member _ _ _ _ _).mp hy)))

/-- The parameter pair and the two requested coordinates lie in
the same finite square. Cancellation therefore gives existence too. -/
theorem design (S T : Finset R) (a : Fin 5 ↪ R) :
    Design (index S T) (cells S T a) := by
  refine ⟨fun p _ _ hx hy he => separates S T a p hx hy he,?_⟩
  intro x y ne
  let f := fun p => (entry a p (index S T x), entry a p (index S T y))
  have hf : Function.Injective f :=
    fun _ _ h => SixGroups.recover a ne (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨p,hp⟩ := (Finite.injective_iff_surjective.mp hf) (x.val.2,y.val.2)
  have hx : entry a p (index S T x) = x.val.2 := congrArg Prod.fst hp
  have hy : entry a p (index S T y) = y.val.2 := congrArg Prod.snd hp
  refine ⟨p,⟨(member _ _ _ _ _).mpr hx,(member _ _ _ _ _).mpr hy⟩,?_⟩
  intro q hq
  exact SixGroups.recover a ne (((member _ _ _ _ _).mp hq.1).trans hx.symm)
    (((member _ _ _ _ _).mp hq.2).trans hy.symm)


omit [Field R] [DecidableEq R] in
theorem full (S T : Finset R) (i : Fin 4) : keep S T (some i.castSucc) = univ := by
  have ne : i.castSucc ≠ (4 : Fin 5) := by revert i; decide
  simp [keep,ne]

theorem sizes (S T : Finset R) (a : Fin 5 ↪ R) (p : R × R) :
    (cells S T a p).card = 4 ∨ (cells S T a p).card = 5 ∨ (cells S T a p).card = 6 := by
  have he : ((cells S T a p).image (index S T)).card = (cells S T a p).card :=
    card_image_iff.mpr (fun _ hx _ hy eq => separates S T a p hx hy eq)
  let e : Fin 4 ↪ Label := (Fin.castLEEmb (by decide : 4 ≤ 5)).trans Function.Embedding.some
  have sub : univ.map e ⊆ (cells S T a p).image (index S T) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    have hk : keep S T (e i) = univ := full S T i
    let x : Sites S T := ⟨(e i,entry a p (e i)),by simpa only [hk] using mem_univ (entry a p (e i))⟩
    exact mem_image.mpr ⟨x,(member _ _ _ _ _).mpr rfl,rfl⟩
  have lo := card_le_card sub
  rw [card_map,card_univ,Fintype.card_fin,he] at lo
  have hi := card_le_univ ((cells S T a p).image (index S T))
  rw [he] at hi
  have hg : Fintype.card Label = 6 := by simp [Label]
  omega

theorem incidence_proof (S T : Finset R) (a : Fin 5 ↪ R) :
    Design (index S T) (cells S T a) ∧
    ∀ p, (cells S T a p).card = 4 ∨ (cells S T a p).card = 5 ∨ (cells S T a p).card = 6 := by
  exact ⟨design S T a,sizes S T a⟩

theorem counts_proof (S T : Finset R) :
    Fintype.card (Sites S T) = 4*Fintype.card R + S.card + T.card ∧
      ∀ i, (fiber (index S T) i).card = (keep S T i).card := by
  have hc (i : Label) : (fiber (index S T) i).card = (keep S T i).card := by
    apply card_bij (fun p _ => p.val.2)
    · intro p hp
      have he : p.val.1 = i := (mem_filter.mp hp).2
      exact he ▸ p.property
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    · intro b hb
      exact ⟨⟨(i,b),hb⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine ⟨?_,hc⟩
  have he : (univ : Finset (Sites S T)).card =
      ∑ i : Label, (fiber (index S T) i).card :=
    card_eq_sum_card_fiberwise (f := index S T) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.sum_option,Fin.sum_univ_castSucc] at he
  have h0 : keep S T none = S := by simp [keep]
  have h4 : keep S T (some (Fin.last 4)) = T := by
    rw [show Fin.last 4 = (4 : Fin 5) by decide]
    simp [keep]
  simp only [hc,full,h0,h4,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  omega

theorem step_proof (S T : Finset R) (hq : 5 ≤ Fintype.card R)
    (h : H (Fintype.card R)) (hs : H S.card) (ht : H T.card) : H (4*Fintype.card R + S.card + T.card) := by
  let a := (Fin.castLEEmb hq).trans (Fintype.equivFin R).symm.toEmbedding
  have r := FramePieces.recurse (design S T a) (sizes S T a) (fun i => by
    rw [(counts_proof S T).2]
    unfold keep
    split
    · exact hs
    · split
      · exact ht
      · rw [card_univ]
        exact h)
  rw [(counts_proof S T).1] at r
  exact r

theorem prime_case {s t : ℕ} (hp : q.Prime) (hq : 5 ≤ q)
    (hs : s ≤ q) (ht : t ≤ q) (h : H q) (h₁ : H s) (h₂ : H t) :
    H (4*q+s+t) := by
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨S,_,es⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod q)))
    (by rw [card_univ,ZMod.card]; exact hs : s ≤ _)
  obtain ⟨T,_,et⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod q)))
    (by rw [card_univ,ZMod.card]; exact ht : t ≤ _)
  have f := step_proof S T
  rw [ZMod.card,es,et] at f
  exact f hq h h₁ h₂

theorem exceptions_proof : H 37 ∧ H 38 ∧ H 60 := by
  have h4 := HananiTables.systems 4 (by decide)
  have h5 := HananiSeeds.systems.1
  have h7 := FortyThree.system
  exact ⟨prime_case (by decide) (by decide) (by decide) (by decide)
      h7 HananiOrders.basic.2.1 (HananiTables.systems 6 (by decide)),
    prime_case (by decide) (by decide) (by decide) (by decide) h7 h5 h5,
    prime_case (by decide) (by decide) (by decide) (by decide)
      (HananiTables.systems 13 (by decide)) h4 h4⟩

end ParticleLoss.AllButOne
