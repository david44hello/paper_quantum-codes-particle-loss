/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OrbitCert.Model
public import ParticleLoss.SlotCount.Statements
public import ParticleLoss.Relabel.Statements
import Mathlib.Tactic

/-! # Recovering all triples by translating the first point to zero -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OrbitCert
open Finset ParticleLoss.Relabel ParticleLoss.SlotCount
variable {p r s : ℕ} [NeZero p]

theorem mem_cell {f : Point p → ℕ} {x y : Point p} : y ∈ cell f x ↔ f y = f x := by
  simp [cell]

theorem shift_inj (a : Fin p) : Function.Injective (shift a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hx
  simpa [shift] using hx

theorem compose (a b : Fin p) (x : Point p) :
    shift a (shift b x) = shift (b+a) x := by simp [shift,add_assoc]

/-- Testing the original cells suffices for sizes after shifting. -/
theorem size (u : Color p r s) (l : Label p r s) (x : Point p) :
    (cell (value u l) x).card = (cell (u (row l)) (shift (offset l) x)).card := by
  refine card_bij (fun y _ => shift (offset l) y) ?_ ?_ ?_
  · intro y hy
    rw [mem_cell] at hy ⊢
    exact hy
  · intro x _ y _ he
    exact shift_inj _ he
  · intro y hy
    have he : shift (offset l) (shift (-offset l) y) = y := by simp [shift]
    refine ⟨shift (-offset l) y,mem_cell.mpr ?_,he⟩
    rw [value,he]
    exact mem_cell.mp hy

/-- The checked triples through the zero of either copy suffice. -/
theorem cover (u : Color p r s) (h : Certified u) (x y z : Point p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ l, value u l y = value u l x ∧ value u l z = value u l x := by
  let a := -x.2
  have hx : shift a x = (x.1,0) := by simp [a,shift]
  have ny := (shift_inj a).ne hxy
  have nz := (shift_inj a).ne hxz
  rw [hx] at ny nz
  obtain ⟨⟨k,b⟩,hy,hz⟩ := h.triples x.1 (shift a y) (shift a z) ny nz ((shift_inj a).ne hyz)
  rw [← hx] at hy hz
  refine ⟨.inl (k,a+b),?_⟩
  simp only [value,row,offset,compose] at hy hz ⊢
  exact ⟨hy,hz⟩

theorem row_partition (u : Color p r s) (l : Label p r s) (x : Point p) :
    ∃! B, table u l B ∧ x ∈ B := by
  refine ⟨cell (value u l) x,⟨⟨x,rfl⟩,mem_cell.mpr rfl⟩,?_⟩
  rintro _ ⟨⟨y,rfl⟩,hx⟩
  ext z
  rw [mem_cell,mem_cell,mem_cell.mp hx]

theorem good (u : Color p r s) (h : Certified u) :
    CoversAll (table u) (fun _ => univ) (fun _ => True) := by
  have hs (l : Label p r s) (B) (hb : table u l B) : B.card = 4 ∨ B.card = 2 := by
    obtain ⟨x,rfl⟩ := hb
    rw [size]
    exact h.sizes _ _
  refine ⟨hs,fun _ _ _ => subset_univ _,fun l x _ => row_partition u l x,?_,?_⟩
  · intro A ha _
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ha
    obtain ⟨l,hy,hz⟩ := cover u h x y z hxy hxz hyz
    have hi : {x,y,z} ⊆ cell (value u l) x := by simp [insert_subset_iff,mem_cell,hy,hz]
    have hl := card_le_card hi
    exact ⟨l,_,⟨x,rfl⟩,(hs l _ ⟨x,rfl⟩).resolve_right (by omega),hi⟩
  · intro A ha _
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ha
    obtain ⟨l,hy,hc⟩ := h.pairs x y hxy
    exact ⟨l,cell (value u l) x,⟨x,rfl⟩,(size _ _ _).trans hc,
      insert_subset (mem_cell.mpr rfl) (singleton_subset_iff.mpr (mem_cell.mpr hy))⟩

/-- The prescribed row count converts coverage into exact incidence. -/
theorem resolves (u : Color p r s) (h : Certified u) : Resolves (table u) := by
  classical
  have hc : Fintype.card (Slot (fun _ : Label p r s => (univ : Finset (Point p)))) ≤
      Nat.card {a : Target (Point p) // True} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
      SlotCount.count,Fintype.card_sigma]
    simp only [Fintype.card_coe,card_univ,sum_const,smul_eq_mul,Point,Label,
      Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    exact le_of_eq h.count
  have hd := good u h
  obtain ⟨hq,hp⟩ := SlotCount.incidence _ _ _ hd hc
  exact ⟨hd.size,row_partition u,fun A ha => (hq A ha).2 trivial,fun A ha => (hp A ha).2 trivial⟩

/-- The translated classes and extra matchings supply all doubling orders. -/
theorem family (u : Color p r s) (h : Certified u) : SortedDesign.Series (2*p) := by
  have hn := NeZero.pos p
  exact Relabel.series _ (resolves u h) (by simp [Point]) (by omega) (even_two.mul_right p)

end ParticleLoss.OrbitCert
