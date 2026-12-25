/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Center.Translation
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Center
open Finset Boson Directions
variable {q N n : ℕ} {G : Type} [AddCommGroup G]

/-- In exponent three the three entries cycle. In exponent two
translation interchanges two pairs. No distinctness is assumed of
the last two entries in the latter argument. -/
theorem stable_multiset (h : Geometry G N) (B : Multiset G)
    (size : B.card = N) (hz : B.sum = 0) (x y : G) (hx : x ∈ B) (hy : y ∈ B) :
    B.map (fun z => z + (y-x)) = B := by
  by_cases same : y = x
  · subst y
    simp
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hy).resolve_left same)
  simp only [Multiset.card_cons] at size
  have first : x + (y-x) = y := by abel
  rcases h with ⟨rfl,three⟩ | ⟨rfl,two⟩
  · obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp (show R.card = 1 by omega)
    simp only [Multiset.sum_cons,Multiset.sum_singleton] at hz
    have ze : z = -(x+y) := eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).trans hz)
    have second : y + (y-x) = z := by
      rw [ze, ← add_sub_assoc, three]
      abel
    have third : z + (y-x) = x := by
      calc
        _ = -(x+x) := by rw [ze]; abel
        _ = x := by rw [three,neg_neg]
    change Multiset.map _ (x ::ₘ y ::ₘ z ::ₘ 0) = _
    simp only [Multiset.map_cons,first,second,third,Multiset.map_zero]
    rw [Multiset.cons_swap z x,Multiset.cons_swap y x]
    rfl
  · obtain ⟨z,w,rfl⟩ := Multiset.card_eq_two.mp (show R.card = 2 by omega)
    change (x ::ₘ y ::ₘ z ::ₘ w ::ₘ (0 : Multiset G)).sum = 0 at hz
    simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hz
    have neg (a : G) : -a = a := (eq_neg_of_add_eq_zero_left (two a)).symm
    have we : w = x+y+z := by
      rw [← add_assoc, ← add_assoc] at hz
      exact (eq_neg_of_add_eq_zero_right hz).trans (neg _)
    have second : y + (y-x) = x := by
      rw [← add_sub_assoc,two,zero_sub,neg]
    have third : z + (y-x) = w := by rw [we, sub_eq_add_neg,neg]; abel
    have fourth : w + (y-x) = z := by
      rw [← third,add_assoc,two,add_zero]
    change Multiset.map _ (x ::ₘ y ::ₘ z ::ₘ w ::ₘ 0) = _
    simp only [Multiset.map_cons,first,second,third,fourth,Multiset.map_zero]
    rw [Multiset.cons_swap y x,Multiset.cons_swap w z]
    rfl

/-- Every occupied difference fixes the entire multiset, even for doubled pairs. -/
theorem stabilizer_proof (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (hi : i ∈ B.toMultiset) (hj : j ∈ B.toMultiset) :
    shift e (e j - e i) B = B := by
  apply Sym.ext
  apply Multiset.map_injective e.injective
  have hs := stable_multiset h (B.toMultiset.map e) (by simp) hz (e i) (e j)
    (Multiset.mem_map.mpr ⟨i,hi,rfl⟩) (Multiset.mem_map.mpr ⟨j,hj,rfl⟩)
  rw [shift,Sym.coe_map,Multiset.map_map]
  rw [Multiset.map_map] at hs
  simpa only [Function.comp_def,move_value] using hs

theorem common_count_proof (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (hi : i ∈ B.toMultiset) (hj : j ∈ B.toMultiset) :
    B.toMultiset.count i = B.toMultiset.count j := by
  have eq := congrArg Sym.toMultiset (stabilizer_proof h e B hz i j hi hj)
  have step := Multiset.count_map_eq_count' _ B.toMultiset (move_inj e (e j - e i)) i
  rw [move_diff] at step
  exact step.symm.trans (congrArg (Multiset.count j) eq)

/-- A zero-sum parent determines a unique centered survivor independent of the
removed occurrence. -/
theorem same_row_proof (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (Y Z : Occ q (N-1))
    (hy : Y.toMultiset + {i} = B.toMultiset) (hz' : Z.toMultiset + {j} = B.toMultiset) :
    shift e (-(e i)) Y = shift e (-(e j)) Z := by
  have hi : i ∈ B.toMultiset := by rw [← hy]; simp
  have hj : j ∈ B.toMultiset := by rw [← hz']; simp
  have fixed := stabilizer_proof h e B hz i j hi hj
  have eq : shift e (-(e i)) B = shift e (-(e j)) B := by
    have aux := congrArg (shift e (-(e j))) fixed
    rwa [shift_add,show -(e j) + (e j - e i) = -(e i) by abel] at aux
  have raw := congrArg Sym.toMultiset eq
  have self (k : Fin q) : move e (-(e k)) k = e.symm 0 := by simp [move]
  simp only [shift,Sym.coe_map,← hy] at raw
  have both : (Y.toMultiset + {i}).map (move e (-(e i))) =
      (Z.toMultiset + {j}).map (move e (-(e j))) := by rw [hz',← hy]; exact raw
  simp only [Multiset.map_add, Multiset.map_singleton, self] at both
  exact Sym.ext (add_right_cancel both)

end ParticleLoss.Center
