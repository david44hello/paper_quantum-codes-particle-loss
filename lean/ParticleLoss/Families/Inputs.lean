/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Model

/-! # Published design-existence inputs to the two families -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- Ray-Chaudhuri and Wilson, Solution of Kirkman's schoolgirl problem,
Proc. Sympos. Pure Math. 19 (1971), 187–203, DOI 10.1090/pspum/019/9959.
Published restatement in Cameron, Parallelisms of Complete Designs (1976),
chapter 7, DOI 10.1017/CBO9780511662102.008. The refereed source used
here is Beth et al., Designs, Codes and Cryptography 29 (2003), p. 63,
proof of Lemma 20. Only the design existence statement is used. -/
def KirkmanInput : Prop :=
  ∀ v : ℕ, 3 ≤ v → v % 6 = 3 → ∃ m, ∃ D : Blocks v m, Uniform D 3 2 ∧ Full D

/-- Vanstone et al., Hanani triple systems, Israel J. Math. 83 (1993),
305–319, DOI 10.1007/BF02784058. Refereed. Retain the number of classes
and their disjointness, omitting the individual class sizes. -/
def HananiInput : Prop :=
  ∀ v : ℕ, 3 ≤ v → v % 6 = 1 → v ≠ 7 → v ≠ 13 →
    ∃ m, ∃ D : Blocks v m, Uniform D 3 2 ∧ 2*m = v+1

/-- Hartman, J. Combin. Theory Ser. A 44 (1987), 182–206, and Ji and Zhu,
SIAM J. Discrete Math. 19 (2005), 420–430, DOI 10.1137/S0895480104440584.
Both refereed. Resolution of the quadruple system only. -/
def QuadrupleInput : Prop :=
  ∀ v : ℕ, v % 12 = 4 ∨ v % 12 = 8 → ∃ m, ∃ D : Blocks v m, Uniform D 4 3 ∧ Full D

/-- Meng, Ji and Du, Discrete Math. 310 (2010), 2007–2020,
DOI 10.1016/j.disc.2010.03.015. Refereed. The resolution includes each
pair exactly once. The order two case is proved separately. -/
def AugmentedInput : Prop :=
  ∀ v : ℕ, 2 < v → v % 12 = 2 ∨ v % 12 = 10 → ∃ m, ∃ D : Blocks v m, Augmented D

/-- A nonnegative witness and an upper bound for every correcting encoder,
with no sign condition on competitors. -/
def Optimal (q N K : ℕ) : Prop :=
  (∃ W : Fin K → Occ q N → ℂ, Nonnegative W ∧ Corrects (splitLoss q N 1) W) ∧
  ∀ J, ∀ V : Fin J → Occ q N → ℂ, Corrects (splitLoss q N 1) V → J ≤ K

end ParticleLoss.Families
