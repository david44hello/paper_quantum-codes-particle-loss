/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixGroups.Blocks
public import ParticleLoss.FramePieces.Statements
public import ParticleLoss.OneOhNine.Statements
import Mathlib.Tactic

/-! # Widths five and nine with two shortened coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SixGroups
open Finset GroupDesign Hanani HananiGlue
variable {R : Type} [Field R] [Fintype R] [DecidableEq R]
theorem counts_proof (S : Finset R) :
    Fintype.card (Sites S) = 4*Fintype.card R + 2*S.card ∧
      ∀ i, (fiber (index S) i).card = (keep S i).card := by
  have hc (i : Label) : (fiber (index S) i).card = (keep S i).card := by
    apply card_bij (fun p _ => p.val.2)
    · intro p hp
      have he : p.val.1 = i := (mem_filter.mp hp).2
      exact he ▸ p.property
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    · intro b hb
      exact ⟨⟨(i,b),hb⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine ⟨?_,hc⟩
  have he : (univ : Finset (Sites S)).card =
      ∑ i : Label, (fiber (index S) i).card :=
    card_eq_sum_card_fiberwise (f := index S) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.sum_option,Fin.sum_univ_castSucc] at he
  have h0 : keep S none = S := by simp [keep]
  have h4 : keep S (some (Fin.last 4)) = S := by
    rw [show Fin.last 4 = (4 : Fin 5) by decide]
    simp [keep]
  simp only [hc,full,h0,h4,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  omega

theorem step_proof (S : Finset R) (hq : 5 ≤ Fintype.card R)
    (h : H (Fintype.card R)) (hs : H S.card) : H (4*Fintype.card R + 2*S.card) := by
  let a := (Fin.castLEEmb hq).trans (Fintype.equivFin R).symm.toEmbedding
  have r := FramePieces.recurse (incidence_proof S a) (sizes_proof S a) (fun i => by
    rw [(counts_proof S).2]
    unfold keep
    split
    · exact hs
    · rw [card_univ]
      exact h)
  rw [(counts_proof S).1] at r
  exact r

theorem use_field {q p k t : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hc : p^k = q)
    (hq : 5 ≤ q) (ht : t ≤ q) (h : H q) (hs : H t) : H (4*q + 2*t) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk,hc]
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (GaloisField p k)))
    (by rw [card_univ,card]; exact ht : t ≤ _)
  have bound := step_proof S
  rw [card,he] at bound
  exact bound hq h hs

theorem systems_proof : H 26 ∧ H 46 := by
  obtain ⟨h5,h9⟩ := HananiSeeds.systems
  exact ⟨use_field (p := 5) (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) h5 HananiOrders.basic.2.1,
    use_field (p := 3) (k := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) h9 h5⟩

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  have eq : OneOhNine.remaining = insert 26 (insert 46 remaining) := by decide +kernel
  rw [OneOhNine.reduction,eq]
  simp only [forall_mem_insert,systems_proof.1,systems_proof.2,true_and]

end ParticleLoss.SixGroups
