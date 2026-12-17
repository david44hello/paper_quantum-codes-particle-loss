/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiGlue.Induction

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiGlue
open Finset Hanani KirkmanGlue Starter GroupDesign HananiFrame HananiLocal
variable {X G I : Type} [Fintype X] [DecidableEq G]
variable {g : X → G} {F : Rows X} {A : G → Classes X}

theorem packing (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) :
    ∀ j B C, combine F A j B → combine F A j C → ∀ x, x ∈ B → x ∈ C → B = C := by
  exact packing_proof hf ha

theorem omission (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) (i : X) :
    ∃! x, ¬ hit (combine F A) (some i) x := by
  exact omission_proof hf ha i

theorem pairs (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) (x y : Point X)
    (hne : x ≠ y) :
    ∃! p : Option X × Finset (Point X), combine F A p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2 := by
  exact pairs_proof hf ha x y hne

theorem assemble (hf : Frame g F) (ha : ∀ a, Aligned (fiber g a) (A a)) :
    Near (combine F A) (fun _ => True) (fun _ => True) none := by
  exact assemble_proof hf ha

theorem fill (h : Four g) (hs : ∀ a, Present (2*(fiber g a).card+1)) :
    Present (2*Fintype.card X+1) := by
  exact fill_proof h hs

/-- Inflate each index to three indices and use the local systems on
the resulting groups. The original groups may be empty. -/
theorem recurse {B : I → Finset X} (h : Design g B)
    (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (hs : ∀ a, H (fiber g a).card) : H (Fintype.card X) := by
  exact recurse_proof h sizes hs

end ParticleLoss.HananiGlue
