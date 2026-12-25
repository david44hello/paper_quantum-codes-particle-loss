/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourDesigns.Model
public import ParticleLoss.Ten.Model

/-! # Short certificates for augmented quadruple resolutions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SortedDesign
open Finset ParticleLoss.Families ParticleLoss.FourDesigns ParticleLoss.Ten
variable {q K : ℕ}

def Good (u : Fin K → Fin q → ℕ) : Prop :=
  (∀ k x, (cell u k x).card = 4 ∨ (cell u k x).card = 2) ∧
  (∀ x y z, x < y → y < z →
    (univ.filter fun k => u k y = u k x ∧ u k z = u k x).card = 1) ∧
  ∀ x y, x < y →
    (univ.filter fun k => u k y = u k x ∧ (cell u k x).card = 2).card = 1

/-- All unrestricted codes beginning at q, with both square-free
sectors as well at each positive doubling. -/
def Series (q : ℕ) : Prop :=
  ∀ g : ℕ, Aug (q*2^g) ∧ Optimal (q*2^g) 4 (((q*2^g)+1)*((q*2^g)+2)/6) ∧
    Ordinary (q*2^(g+1)) ∧ AllCodes (q*2^(g+1))

end ParticleLoss.SortedDesign
