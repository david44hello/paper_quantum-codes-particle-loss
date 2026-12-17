/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tensor.Model
public import ParticleLoss.Successive.Square
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Tensor
open Finset Nested SquareFree Ordered
open scoped ComplexConjugate
variable {q N t : ℕ}

theorem labels_append (Y E : StringOf q) :
    (Y ++ E).toFinset = Y.toFinset ∪ E.toFinset := by
  ext i
  simp

theorem inv_append (Y E : StringOf q) (hd : (Y ++ E).Nodup) :
    inversions (Y ++ E) = inversions Y + inversions E + crossings Y.toFinset E.toFinset := by
  induction Y with
  | nil => simp [inversions, crossings]
  | cons i L ih =>
    obtain ⟨hi,tail⟩ := List.nodup_cons.mp hd
    have hY : Disjoint ({i} : Finset (Fin q)) L.toFinset := by
      simp only [disjoint_singleton_left,List.mem_toFinset]
      exact fun h => hi (List.mem_append.mpr (.inl h))
    have hLE := List.disjoint_toFinset_iff_disjoint.mpr tail.disjoint
    rw [List.cons_append, inversions, inversions, ih tail, labels_append,
      List.toFinset_cons, ← singleton_union, crossing_union _ _ _ hY,
      Successive.crossing_union_right _ _ _ hLE]
    omega

theorem orientations_proof (fermion : Bool) (Y E : StringOf q) (hd : (Y ++ E).Nodup) :
    orient fermion (Y ++ E) =
      orient fermion Y * orient fermion E * parity fermion Y.toFinset E.toFinset := by
  cases fermion <;> simp [orient, parity, inv_append Y E hd, pow_add]

theorem symmetric_perm_proof (v : Boson.Occ q N → ℂ) {L M : StringOf q} (h : L.Perm M) :
    symmetric v L = symmetric v M := by
  have eq : (L : Multiset (Fin q)) = M := Quot.sound h
  rw [symmetric, symmetric, eq]

theorem two_sign (fermion : Bool) (i j : Fin q) (hne : i ≠ j) :
    orient fermion [i,j] = (if fermion then -1 else 1) * orient fermion [j,i] := by
  have h := crossing_swap ({i} : Finset (Fin q)) {j} (by simpa using hne)
  rw [card_singleton,card_singleton,one_mul] at h
  have empty (k : Fin q) : crossings {k} ∅ = 0 := by simp [crossings]
  have cases : (crossings {i} {j} = 0 ∧ crossings {j} {i} = 1) ∨
      (crossings {i} {j} = 1 ∧ crossings {j} {i} = 0) := by omega
  rcases cases with ⟨u,v⟩ | ⟨u,v⟩ <;> cases fermion <;>
    simp [orient,inversions,empty,u,v]

theorem orient_swap (fermion : Bool) (A B : StringOf q) (i j : Fin q)
    (hd : (A ++ i :: j :: B).Nodup) :
    orient fermion (A ++ i :: j :: B) =
      (if fermion then -1 else 1) * orient fermion (A ++ j :: i :: B) := by
  have p : (i :: j :: B).Perm (j :: i :: B) := List.Perm.swap _ _ _
  have hd' := (p.append_left A).nodup_iff.mp hd
  have hne : i ≠ j := by
    have no := (List.nodup_cons.mp hd.of_append_right).1
    exact fun h => no (List.mem_cons.mpr (.inl h))
  have eq : ([i,j] : StringOf q).toFinset = [j,i].toFinset := by
    ext a
    simp [or_comm]
  rw [orientations_proof fermion A _ hd, orientations_proof fermion A _ hd',
    List.toFinset_eq_of_perm _ _ p]
  have h₁ := orientations_proof fermion [i,j] B hd.of_append_right
  have h₂ := orientations_proof fermion [j,i] B hd'.of_append_right
  rw [two_sign fermion i j hne, eq] at h₁
  simp only [List.cons_append, List.nil_append] at h₁ h₂
  rw [h₁,h₂]
  ring

theorem square_swap_proof (fermion : Bool) (v : Sector q N → ℂ)
    (A B : StringOf q) (i j : Fin q) :
    squareFree fermion v (A ++ i :: j :: B) =
      (if fermion then -1 else 1) * squareFree fermion v (A ++ j :: i :: B) := by
  have p : (A ++ i :: j :: B).Perm (A ++ j :: i :: B) :=
    (List.Perm.swap _ _ _).append_left A
  by_cases hd : (A ++ i :: j :: B).Nodup
  · rw [squareFree, squareFree, ite_eq_left hd, ite_eq_left (p.nodup_iff.mp hd),
      List.toFinset_eq_of_perm _ _ p, orient_swap fermion A B i j hd]
    ring
  · simp only [squareFree, ite_eq_right hd, ite_eq_right (mt p.nodup_iff.mpr hd),mul_zero]

theorem symmetric_cross_proof (v w : Boson.Occ q N → ℂ)
    {P Q : List (Fin q × Fin q)} (h : P.Perm Q) :
    cross (symmetric v) (symmetric w) P = cross (symmetric v) (symmetric w) Q := by
  unfold cross
  rw [symmetric_perm_proof v (h.map Prod.fst), symmetric_perm_proof w (h.map Prod.snd)]

theorem square_cross_proof (fermion : Bool) (v w : Sector q N → ℂ)
    {P Q : List (Fin q × Fin q)} (h : P.Perm Q) :
    cross (squareFree fermion v) (squareFree fermion w) P =
      cross (squareFree fermion v) (squareFree fermion w) Q := by
  suffices aux : ∀ A, cross (squareFree fermion v) (squareFree fermion w) (A ++ P) =
      cross (squareFree fermion v) (squareFree fermion w) (A ++ Q) from aux []
  induction h with
  | nil => intro A; rfl
  | cons a _ ih =>
    intro A
    simpa only [List.append_assoc,List.singleton_append] using ih (A ++ [a])
  | swap a b B =>
    intro A
    simp only [cross,List.map_append,List.map_cons]
    rw [square_swap_proof fermion v (A.map Prod.fst) (B.map Prod.fst) b.1 a.1,
        square_swap_proof fermion w (A.map Prod.snd) (B.map Prod.snd) b.2 a.2]
    cases fermion <;> simp
  | trans _ _ ih ih' => intro A; exact (ih A).trans (ih' A)

end ParticleLoss.Tensor
