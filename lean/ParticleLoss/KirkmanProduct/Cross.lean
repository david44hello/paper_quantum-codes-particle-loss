/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanProduct.Model
import Mathlib.Tactic

/-! # Determining the row and the shift for every pair -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

variable [NeZero n]
variable {u : Fin K → Fin m → α} {v : Fin L → Fin n → β} {s : Fin K → Fin m → Fin 3}

omit [NeZero n] in
theorem unit_diff (odd : Odd n) (a b : Fin 3) (ne : a ≠ b) :
    IsUnit ((a.val : ZMod n) - b.val) := by
  have two : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr odd.coprime_two_left
  have neg := two.neg
  fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | norm_num [two,neg]

omit [NeZero n] in
theorem find_shift (odd : Odd n) (a b : Fin 3) (ne : a ≠ b) (y z : ZMod n) :
    ∃! r : ZMod n, y - (a.val : ZMod n)*r = z - (b.val : ZMod n)*r := by
  have bij := IsUnit.isUnit_iff_mulLeft_bijective.mp (unit_diff odd a b ne)
  obtain ⟨r,hr⟩ := bij.surjective (y-z)
  refine ⟨r,?_,?_⟩
  · change ((a.val : ZMod n) - b.val) * r = y-z at hr
    linear_combination -hr
  · intro d hd
    apply bij.injective
    rw [hr]
    change ((a.val : ZMod n) - b.val) * d = y-z
    linear_combination -hd

omit [DecidableEq α] in
theorem inside (hv : Table v) (u : Fin K → Fin m → α) (s : Fin K → Fin m → Fin 3)
    (x : Fin m) (y z : ZMod n) (ne : y ≠ z) :
    ∃! j, label u v s j (x,y) = label u v s j (x,z) := by
  obtain ⟨j,hj,uniq⟩ := hv.pairs _ _ ((index n).injective.ne ne)
  refine ⟨.inl j,by simp [label,hj],?_⟩
  rintro (l | ⟨k,r⟩) he
  · exact congrArg Sum.inl (uniq l (by simpa [label] using he))
  · simp [label,ne] at he

omit [DecidableEq β] in
theorem outside (hu : Table u) (v : Fin L → Fin n → β) (hs : Separates u s)
    (odd : Odd n) (x w : Fin m) (y z : ZMod n) (ne : x ≠ w) :
    ∃! j, label u v s j (x,y) = label u v s j (w,z) := by
  obtain ⟨k,hk,uk⟩ := hu.pairs x w ne
  have dist : s k x ≠ s k w := fun he => ne (hs _ _ _ hk he)
  obtain ⟨r,hr,ur⟩ := find_shift odd _ _ dist y z
  refine ⟨.inr (k,r),by simp [label,hk,hr],?_⟩
  rintro (j | ⟨l,d⟩) he
  · simp [label,ne] at he
  · simp only [label,Sum.inr.injEq,Prod.mk.injEq] at he
    have hl := uk l he.1
    subst l
    rw [ur d he.2]

theorem pairs (hu : Table u) (hv : Table v) (hs : Separates u s) (odd : Odd n)
    (a b : Fin (m*n)) (ne : a ≠ b) : ∃! j, product u v s j a = product u v s j b := by
  have hn := (grid m n).injective.ne ne
  unfold product
  let P := fun j => label u v s j (grid m n a) = label u v s j (grid m n b)
  have tr (i) : label u v s (rows K L n i) (grid m n a) =
      label u v s (rows K L n i) (grid m n b) ↔ P (rows K L n i) := Iff.rfl
  apply ((rows K L n).existsUnique_congr tr).mpr
  unfold P
  generalize grid m n a = A, grid m n b = B at hn ⊢
  obtain ⟨x,y⟩ := A
  obtain ⟨w,z⟩ := B
  by_cases eq : x = w
  · subst w
    exact inside hv u s x y z (fun h => hn (Prod.ext rfl h))
  · exact outside hu v hs odd x w y z eq

end ParticleLoss.KirkmanProduct
