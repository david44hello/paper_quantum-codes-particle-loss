/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Merge
import Mathlib.Tactic

/-! # A round-robin factorization of every even complete graph -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- The extra point is matched with the midpoint in each colour.
Its value on a loop is immaterial. -/
def edge {A : Type} [AddZeroClass A] : Option A → Option A → A
  | none, none => 0
  | none, some y => y+y
  | some x, none => x+x
  | some x, some y => x+y

theorem edge_comm {A : Type} [AddCommGroup A] (x y : Option A) :
    edge x y = edge y x := by
  cases x <;> cases y <;> simp [edge,add_comm]

theorem edge_unique {A : Type} [AddCommGroup A]
    (double : Function.Bijective (fun x : A => x+x)) (x : Option A) (a : A) :
    ∃! y, x ≠ y ∧ edge x y = a := by
  cases x with
  | none =>
    obtain ⟨u,hu⟩ := double.2 a
    refine ⟨some u, ⟨by simp,hu⟩,?_⟩
    rintro (_ | y) ⟨ne,he⟩
    · exact (ne rfl).elim
    · exact congrArg some (double.1 (he.trans hu.symm))
  | some x =>
    by_cases eq : x+x = a
    · refine ⟨none, ⟨by simp,eq⟩,?_⟩
      rintro (_ | y) ⟨ne,he⟩
      · rfl
      · exact (ne (congrArg some (add_left_cancel (eq.trans he.symm)))).elim
    · have ne : x ≠ a-x := fun e => eq (by calc
        x+x = x+(a-x) := congrArg (x+·) e
        _ = a := by abel)
      refine ⟨some (a-x),⟨by simpa using ne,by simp [edge]⟩,?_⟩
      rintro (_ | y) ⟨hne,he⟩
      · exact (eq he).elim
      · change x+y=a at he
        rw [← he, add_sub_cancel_left]

variable {A : Type} [AddCommGroup A]

def games (f : Fin q ≃ Option A) (g : Fin K ≃ A) : Blocks q K :=
  fun k B => ∃ x y, x ≠ y ∧ edge (f x) (f y) = g k ∧ B = {x,y}

theorem games_at (f : Fin q ≃ Option A) (g : Fin K ≃ A) {k B i}
    (h : games f g k B) (hi : i ∈ B) :
    ∃ j, i ≠ j ∧ edge (f i) (f j) = g k ∧ B = {i,j} := by
  obtain ⟨x,y,ne,e,rfl⟩ := h
  rcases mem_insert.mp hi with rfl | hy
  · exact ⟨y,ne,e,rfl⟩
  obtain rfl := mem_singleton.mp hy
  exact ⟨x,Ne.symm ne,(edge_comm _ _).trans e,pair_comm _ _⟩

theorem games_unique (f : Fin q ≃ Option A) (g : Fin K ≃ A)
    (x y : Fin q) (ne : x ≠ y) {k} (h : games f g k {x,y}) :
    edge (f x) (f y) = g k := by
  obtain ⟨j,_,e,eq⟩ := games_at f g h (mem_insert_self _ _)
  have mem : y ∈ ({x,j} : Finset (Fin q)) := by rw [← eq]; simp
  have same : y = j := (mem_singleton.mp ((mem_insert.mp mem).resolve_left (Ne.symm ne)))
  rwa [same]

theorem games_resolution (f : Fin q ≃ Option A) (g : Fin K ≃ A)
    (double : Function.Bijective (fun x : A => x+x)) :
    Uniform (games f g) 2 2 ∧ Full (games f g) := by
  have size (k B) (h : games f g k B) : B.card = 2 := by
    obtain ⟨x,y,ne,_,rfl⟩ := h
    simp [ne]
  refine ⟨⟨size,?_,?_⟩,?_⟩
  · intro k B C hb hc i hi hj
    obtain ⟨x,hx,ex,rfl⟩ := games_at f g hb hi
    obtain ⟨y,hy,ey,rfl⟩ := games_at f g hc hj
    have eq : f x = f y := (edge_unique double (f i) (g k)).unique ⟨f.injective.ne hx,ex⟩ ⟨f.injective.ne hy,ey⟩
    rw [f.injective eq]
  · intro B hb
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hb
    obtain ⟨k,hk⟩ := g.surjective (edge (f x) (f y))
    refine ⟨(k,{x,y}),⟨⟨x,y,ne,hk.symm,rfl⟩,hb,Subset.rfl⟩,?_⟩
    rintro ⟨l,C⟩ ⟨hl,hc,hs⟩
    have eq : ({x,y} : Finset (Fin q)) = C := eq_of_subset_of_card_le hs (le_of_eq (hc.trans hb.symm))
    subst C
    exact Prod.ext (g.injective ((games_unique f g x y ne hl).symm.trans hk.symm)) rfl
  · intro k i
    obtain ⟨u,ne,eq⟩ := (edge_unique double (f i) (g k)).exists
    obtain ⟨j,rfl⟩ := f.surjective u
    exact ⟨{i,j},⟨i,j,fun e => ne (congrArg f e),eq,rfl⟩,mem_insert_self _ _⟩

theorem matching_resolution (hq : 2 ≤ q) (even : Even q) :
    ∃ F : Blocks q (q-1), Uniform F 2 2 ∧ Full F := by
  have nz : NeZero (q-1) := ⟨by omega⟩
  have odd : Odd (q-1) := by
    obtain ⟨m,hm⟩ := even
    exact ⟨m-1,by omega⟩
  let f : Fin q ≃ Option (ZMod (q-1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, ZMod.card, Fintype.card_fin]; omega)
  let g : Fin (q-1) ≃ ZMod (q-1) :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])
  refine ⟨games f g,games_resolution f g ?_⟩
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have he (x : ZMod (q-1)) : x+x = (u : ZMod (q-1)) * x := by
    rw [← two_mul, show (u : ZMod (q-1)) = 2 by simp [u]]
  have surj : Function.Surjective (fun x : ZMod (q-1) => x+x) := by
    intro y
    refine ⟨(↑(u⁻¹) : ZMod (q-1)) * y,?_⟩
    simp only [he, ← mul_assoc, Units.mul_inv, one_mul]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,rfl⟩

end ParticleLoss.Families
