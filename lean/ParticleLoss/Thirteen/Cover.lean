/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Masks
public import ParticleLoss.Thirteen.Pair
import Mathlib.Tactic

/-! # The remaining triples cover every free pair once -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

abbrev Order := Equiv.Perm Point

def Arranged (D : Blocks 13 K) (a b : Fin K) (t : Bool) (p : Order) : Prop :=
  ∀ i j, i ≠ j →
    (Together D a (p i) (p j) ↔ (place t i).1 = (place t j).1) ∧
    (Together D b (p i) (p j) ↔ (place t i).2 = (place t j).2)

def Remaining (D : Blocks 13 K) (a b : Fin K) (p : Order) (x : Tile) : Prop :=
  ∃ (k : Fin K) (A : Finset Point), k ≠ a ∧ k ≠ b ∧ D k (A.image p) ∧ code A = x

variable {a b k : Fin K} {t : Bool} {p : Order}

theorem family_linear (h : Uniform D 3 2) (a b : Fin K) (p : Order) :
    LinearFamily (Remaining D a b p) := by
  rintro _ _ ⟨k,A,_,_,ha,rfl⟩ ⟨l,B,_,_,hb,rfl⟩ meet
  obtain ⟨i,hi,j,hj,lt,hu,hv⟩ := shared_pair meet
  have eq : (k,A.image p) = (l,B.image p) :=
    (h.steiner {p i,p j} (by simp [p.injective.ne lt.ne])).unique
      ⟨ha,h.size _ _ ha,insert_subset (mem_image_of_mem _ hi)
        (singleton_subset_iff.mpr (mem_image_of_mem _ hj))⟩
      ⟨hb,h.size _ _ hb,insert_subset (mem_image_of_mem _ hu)
        (singleton_subset_iff.mpr (mem_image_of_mem _ hv))⟩
  exact congrArg code (Finset.image_injective p.injective (congrArg Prod.snd eq))

theorem sorted_three (A : Finset Point) (hc : A.card = 3) :
    ∃ i j k : Point, i < j ∧ j < k ∧ A = {i,j,k} := by
  let e := A.orderEmbOfFin hc
  refine ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),?_⟩
  have he : univ.image e = A := A.image_orderEmbOfFin_univ hc
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide] at he
  simpa using he.symm

theorem free_inside (h : Uniform D 3 2) (arr : Arranged D a b t p)
    (na : k ≠ a) (nb : k ≠ b) {A : Finset Point} (ok : D k (A.image p))
    {i j : Point} (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : free t i j = true := by
  have co : Together D k (p i) (p j) := ⟨_,ok,mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩
  have neq := p.injective.ne lt.ne
  rw [free,decide_eq_true_eq]
  exact ⟨lt, fun he => na (pair_unique h neq co ((arr i j lt.ne).1.mpr he)),
    fun he => nb (pair_unique h neq co ((arr i j lt.ne).2.mpr he))⟩

theorem available_tile (h : Uniform D 3 2) (arr : Arranged D a b t p)
    (x : Tile) (hx : Remaining D a b p x) : x ∈ tiles t := by
  obtain ⟨k,A,na,nb,ok,rfl⟩ := hx
  have size := h.size _ _ ok
  rw [card_image_of_injective _ p.injective] at size
  obtain ⟨i,j,l,ij,jl,rfl⟩ := sorted_three A size
  have f (u v : Point) (hu : u ∈ ({i,j,l} : Finset Point)) (hv : v ∈ ({i,j,l} : Finset Point)) :=
    free_inside h arr na nb ok hu hv
  rw [tile_eq ij jl]
  refine List.mem_flatMap.mpr ⟨i,by simp [points],List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨by simp [points],f i j (by simp) (by simp) ij⟩,
      List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨by simp [points],?_⟩,rfl⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨f i l (by simp) (by simp) (ij.trans jl),
    f j l (by simp) (by simp) jl⟩

theorem available_pairs (h : Uniform D 3 2) (arr : Arranged D a b t p) :
    Available (Remaining D a b p) (edges t) (tiles t) := by
  intro e he
  obtain ⟨i,_,mapped⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mapped
  have hf := (List.mem_filter.mp hj).2
  rw [free,decide_eq_true_eq] at hf
  obtain ⟨lt,nr,nc⟩ := hf
  obtain ⟨⟨k,B⟩,hk,_,sub⟩ :=
    (h.steiner {p i,p j} (by simp [p.injective.ne lt.ne])).exists
  change D k B at hk
  have hi : p i ∈ B := sub (by simp)
  have hj' : p j ∈ B := sub (by simp)
  have co : Together D k (p i) (p j) := ⟨_,hk,hi,hj'⟩
  have na : k ≠ a := by
    rintro rfl
    exact nr ((arr i j lt.ne).1.mp co)
  have nb : k ≠ b := by
    rintro rfl
    exact nc ((arr i j lt.ne).2.mp co)
  let A := B.image p.symm
  have hx : Remaining D a b p (code A) :=
    ⟨k,A,na,nb,by simpa [A,image_image] using hk,rfl⟩
  have mi : i ∈ A := mem_image.mpr ⟨_,hi,p.symm_apply_apply _⟩
  have mj : j ∈ A := mem_image.mpr ⟨_,hj',p.symm_apply_apply _⟩
  exact ⟨_,available_tile h arr _ hx,hx,covers_edge mi mj lt⟩

end ParticleLoss.Thirteen
