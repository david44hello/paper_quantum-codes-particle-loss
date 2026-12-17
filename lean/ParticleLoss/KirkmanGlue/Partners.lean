/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Embedding
import Mathlib.Tactic

/-! # The two partners of infinity in each row -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

variable {D : System V I}

theorem mem_center (i j : X) (b : Bool) :
    some (b,j) ∈ center i ↔ j = i := by
  cases b <;> simp [center]

theorem center_size (i : X) : (center i).card = 3 := by simp [center]

theorem center_infty (i : X) : none ∈ center i := none_mem_insertNone

theorem partner_list (h : On D (fun _ => True) (fun _ => True)) (o : V) (i : I) :
    ∃ a : Bool → V, Function.Injective a ∧ (∀ b, a b ≠ o) ∧
      ∃ B, D i B ∧ o ∈ B ∧ (∀ x, x ∈ B ↔ x = o ∨ ∃ b, x = a b) := by
  classical
  obtain ⟨B,⟨hb,ho⟩,_⟩ := h.row i trivial o trivial
  have hsize : (B.erase o).card = 2 := by rw [card_erase_of_mem ho,h.size _ _ hb]
  obtain ⟨x,y,hn,he⟩ := card_eq_two.mp hsize
  have hn' : o ≠ x ∧ o ≠ y := by
    simpa [he] using (notMem_erase o B)
  refine ⟨fun b => if b then y else x,?_,?_,B,hb,ho,?_⟩
  · intro b c
    cases b <;> cases c <;> simp [hn,hn.symm]
  · intro b
    cases b <;> simp [Ne.symm hn'.1,Ne.symm hn'.2]
  · intro z
    have he' : B = insert o ({x,y} : Finset V) := by rw [← he,insert_erase ho]
    rw [he']
    simp [Bool.exists_bool]

def name (o : V) (a : I → Bool → V) : Point I → V
  | none => o
  | some (b,i) => a i b

theorem partners (h : On D (fun _ => True) (fun _ => True)) (o : V) :
    ∃ e : Point I ≃ V, ∀ i, D i ((center i).map e.toEmbedding) := by
  choose a ha using partner_list h o
  choose B hb using fun i => (ha i).2.2
  have member (i : I) (b : Bool) : a i b ∈ B i :=
    ((hb i).2.2 _).mpr (.inr ⟨b,rfl⟩)
  have hit (i : I) {x : V} (hx : x ∈ B i) :
      D i (B i) ∧ o ∈ B i ∧ x ∈ B i := ⟨(hb i).1,(hb i).2.1,hx⟩
  have inj : Function.Injective (name o a) := by
    rintro (_|⟨b,i⟩) (_|⟨c,j⟩) he
    · rfl
    · exact ((ha j).2.1 c he.symm).elim
    · exact ((ha i).2.1 b he).elim
    · change a i b = a j c at he
      have eq : (i,B i) = (j,B j) :=
        (h.pair o (a i b) trivial trivial ((ha i).2.1 b).symm).unique
          (hit i (member i b)) (hit j (he.symm ▸ member j c))
      have ij := congrArg Prod.fst eq
      change i = j at ij
      subst j
      rw [(ha i).1 he]
  have onto : Function.Surjective (name o a) := by
    intro x
    by_cases hx : x = o
    · exact ⟨none,hx.symm⟩
    obtain ⟨⟨i,A⟩,⟨hA,ho,hxA⟩,_⟩ := h.pair o x trivial trivial (Ne.symm hx)
    have he : A = B i := (h.row i trivial o trivial).unique ⟨hA,ho⟩ ⟨(hb i).1,(hb i).2.1⟩
    obtain ⟨b,heq⟩ := (((hb i).2.2 x).mp (he ▸ (show x ∈ A from hxA))).resolve_left hx
    exact ⟨some (b,i),heq.symm⟩
  let e := Equiv.ofBijective (name o a) ⟨inj,onto⟩
  refine ⟨e,fun i => ?_⟩
  have sub : (center i).map e.toEmbedding ⊆ B i := by
    intro x hx
    obtain ⟨_|⟨b,j⟩,hy,rfl⟩ := mem_map.mp hx
    · exact (hb i).2.1
    · obtain rfl := (mem_center _ _ _).mp hy
      exact member _ _
  rw [eq_of_subset_of_card_le sub (by rw [card_map,center_size,h.size _ _ (hb i).1])]
  exact (hb i).1

end ParticleLoss.KirkmanGlue
