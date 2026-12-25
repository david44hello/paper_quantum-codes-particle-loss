/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Cover
import Mathlib.Tactic

/-! # Almost parallel classes yield distinct unions of four triples -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

variable {a b k : Fin K} {p : Order} {L : List ℕ}

theorem enumeration (A : Fin 4 → Finset Point)
    (ha : ∀ i, vertices (A i) ∈ L) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (s : Finset (Fin 4)) (V : Finset Point) (hv : ∀ i ∈ s, Disjoint (A i) V) :
    vertices (s.biUnion A ∪ V) ∈ unions L s.card (vertices V) := by
  induction s using Finset.induction_on generalizing V with
  | empty => simp [unions]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, unions]
    refine List.mem_flatMap.mpr ⟨vertices (A i),ha i,?_⟩
    rw [ite_eq_left (vertex_disjoint (hv i (mem_insert_self i s))),
      ← vertex_union, biUnion_insert, union_comm (A i) (s.biUnion A), union_assoc]
    apply ih
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    exact disjoint_union_right.mpr ⟨hd j i ne,hv j (mem_insert_of_mem hj)⟩

open scoped Classical in
def covered (D : Blocks 13 K) (p : Order) (k : Fin K) : Finset Point :=
  univ.filter fun i => Through D 3 (p i) k

theorem covered_mem (D : Blocks 13 K) (p : Order) (k : Fin K) (i : Point) :
    i ∈ covered D p k ↔ Through D 3 (p i) k := by
  classical
  simp [covered]

theorem relabel_block (p : Order) (B : Finset Point) (i : Point) :
    i ∈ B.image p.symm ↔ p i ∈ B := by
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using hj
  · exact fun hi => ⟨p i,hi,p.symm_apply_apply _⟩

theorem full_class (h : Resolution D r) (nk : k ≠ r) (na : k ≠ a) (nb : k ≠ b)
    (incl : ∀ y, Remaining D a b p y → y.2 ∈ L) :
    vertices (covered D p k) ∈ unions L 4 0 := by
  obtain ⟨F,inj,blocks⟩ := four_blocks h nk
  let A := fun i => (F i).image p.symm
  have ok (i) : D k (F i) := (blocks _).mpr ⟨i,rfl⟩
  have image (i) : (A i).image p = F i := by simp [A,image_image]
  have incl' (i) : vertices (A i) ∈ L :=
    incl (code (A i)) ⟨k,A i,na,nb,by rw [image]; exact ok i,rfl⟩
  have disj (i j) (ne : i ≠ j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro v hi hj
    exact ne (inj (h.sts.packing k _ _ (ok i) (ok j) (p v)
      ((relabel_block p (F i) v).mp hi) ((relabel_block p (F j) v).mp hj)))
  have eq : univ.biUnion A = covered D p k := by
    ext i
    rw [mem_biUnion,covered_mem]
    constructor
    · rintro ⟨j,_,hj⟩
      exact ⟨F j,ok j,h.sts.size _ _ (ok j),(relabel_block p (F j) i).mp hj⟩
    · rintro ⟨B,hb,_,hi⟩
      obtain ⟨j,rfl⟩ := (blocks B).mp hb
      exact ⟨j,mem_univ _, (relabel_block p (F j) i).mpr hi⟩
  have hs := enumeration A incl' disj univ ∅ (by simp)
  rw [eq, union_empty,card_univ,Fintype.card_fin,show vertices ∅ = 0 from rfl] at hs
  exact hs

theorem distinct_covered (h : Resolution D r) (p : Order) (k l : Fin K)
    (nk : k ≠ r) (he : vertices (covered D p k) = vertices (covered D p l)) : k = l := by
  obtain ⟨x,hx⟩ := (h.almost k nk).exists
  have hl : ¬ Through D 3 x l := by
    intro hc
    obtain ⟨i,rfl⟩ := p.surjective x
    have hi := (covered_mem D p l i).mpr hc
    rw [← vertex_inj he] at hi
    exact hx ((covered_mem D p k i).mp hi)
  exact (missed_once h.sts h.count x).unique hx hl

end ParticleLoss.Thirteen
