/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanProduct.Positions
public import ParticleLoss.KirkmanProduct.Cross
import Mathlib.Tactic

/-! # The two kinds of rows each partition the product into triples -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

variable [NeZero n]
variable {u : Fin K → Fin m → α} {v : Fin L → Fin n → β} {s : Fin K → Fin m → Fin 3}

abbrev groupAt (u : Fin K → Fin m → α) (v : Fin L → Fin n → β)
    (s : Fin K → Fin m → Fin 3) (j : Row K L n) (p : Fin m × ZMod n) :=
  univ.filter fun q => label u v s j q = label u v s j p

theorem inner_size (u : Fin K → Fin m → α) (hv : Table v) (s : Fin K → Fin m → Fin 3)
    (j : Fin L) (x : Fin m) (y : ZMod n) :
    (groupAt u v s (.inl j) (x,y)).card = 3 := by
  rw [← hv.size j (index n y)]
  apply card_bij' (fun p _ => index n p.2) (fun z _ => (x,(index n).symm z))
  · rintro ⟨w,z⟩ h
    simp only [groupAt,mem_filter,label,Sum.inl.injEq,Prod.mk.injEq] at h
    exact mem_filter.mpr ⟨mem_univ _,h.2.2⟩
  · intro z h
    simp [groupAt,label,(mem_filter.mp h).2]
  · rintro ⟨w,z⟩ h
    simp only [groupAt,mem_filter,label,Sum.inl.injEq,Prod.mk.injEq] at h
    simp [h.2.1]
  · intro z _
    exact (index n).apply_symm_apply z

theorem outer_size (hu : Table u) (v : Fin L → Fin n → β) (s : Fin K → Fin m → Fin 3)
    (k : Fin K) (r : ZMod n) (x : Fin m) (y : ZMod n) :
    (groupAt u v s (.inr (k,r)) (x,y)).card = 3 := by
  let base := y - ((s k x).val : ZMod n) * r
  rw [← hu.size k x]
  apply card_bij' (fun p _ => p.1) (fun w _ => (w,base + ((s k w).val : ZMod n) * r))
  · rintro ⟨w,z⟩ h
    simp only [groupAt,mem_filter,label,Sum.inr.injEq,Prod.mk.injEq] at h
    exact mem_filter.mpr ⟨mem_univ _,h.2.1⟩
  · intro w h
    simp [groupAt,label,(mem_filter.mp h).2,base]
  · rintro ⟨w,z⟩ h
    simp only [groupAt,mem_filter,label,Sum.inr.injEq,Prod.mk.injEq] at h
    exact Prod.ext rfl (sub_eq_iff_eq_add.mp h.2.2).symm
  · intro w _
    rfl

theorem multiply_proof (hu : Table u) (hv : Table v) (hs : Separates u s)
    (odd : Odd n) : Table (product u v s) := by
  refine ⟨?_,pairs hu hv hs odd⟩
  intro j x
  have eq : (cell (product u v s) j x).card =
      (groupAt u v s (rows K L n j) (grid m n x)).card :=
    card_equiv (grid m n) (fun _ => by
      unfold cell groupAt
      rw [mem_filter,mem_filter]
      simp only [mem_univ,product])
  rw [eq]
  generalize rows K L n j = J, grid m n x = X
  obtain ⟨w,z⟩ := X
  rcases J with r | ⟨k,r⟩
  · exact inner_size u hv s r w z
  · exact outer_size hu v s k r w z

end ParticleLoss.KirkmanProduct
