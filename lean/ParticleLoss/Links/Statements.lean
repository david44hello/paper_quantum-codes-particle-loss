/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Links.MatrixEntries

@[expose] public section
noncomputable section

namespace ParticleLoss.Links
open Finset Nested Progression Families Comparison
open scoped ComplexConjugate ComplexOrder
variable {q N t K : ℕ} {I A E S : Type}

/-- The upper panel at the half-loss boundary, for all mode counts
including those outside the progression. -/
theorem half_loss (ht : 1 ≤ t) (hq : 2*t ≤ q) (fermion : Bool) :
    Maximum q (2*t) t fermion 1 := by
  exact half_loss_proof ht hq fermion

theorem boson_half_loss (ht : 1 ≤ t) (hq : 1 ≤ q) :
    Rates.optimum q (2*t) t .boson 1 := by
  exact boson_half_loss_proof ht hq

/-- The strict two-mode exclusion in the lower panel, also valid at
odd counts without excluding equality after rounding. -/
theorem strict_bound (hN : 7 ≤ N) {C : TwoMode.Encoder K} (h : TwoMode.Corrects N C) :
    2*K < N := by
  exact strict_bound_proof hN h

/-- The rounded comparison size can itself be realized on a supplied
nested design. This makes no claim for other packings. -/
theorem rounded_code (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω) :
    0 < rounded D ∧ ∃ ι : Fin (rounded D) ↪ Fin K,
      Corrects (splitLoss q N t false) (fun k => Nested.word D ω (ι k)) := by
  exact rounded_code_proof D hω

theorem triple_size {D : Blocks q K} (d : Uniform D 3 2) (k : Fin K) :
    3 * classSize D k 3 + missed D k = q := by
  exact triple_size_proof d k

theorem mixed_size {D : Blocks q K} (d : Augmented D) (k : Fin K) :
    4 * classSize D k 4 + 2 * classSize D k 2 = q := by
  exact mixed_size_proof d k

/-- The entire second residue class in the discussion. -/
theorem extra_residue (input : QuadrupleInput) (h : q % 12 = 8) :
    ¬ Nat.ModEq (modulus 4) q 4 ∧
      ∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D := by
  exact extra_residue_proof input h

/-- A common marginal really is a density matrix at positive dimension. -/
theorem density [Fintype I] [Fintype A] [Fintype E]
    {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (hk : 0 < K) (hn : Bound.Normalized V) (ho : Orth W) (hc : Common V W G) :
    (Matrix.of G).PosSemidef ∧ Matrix.trace (Matrix.of G) = 1 := by
  exact density_proof hk hn ho hc

/-- The joint reference and environment state is a product. -/
theorem reference_product [Fintype A] {V : Split I A E}
    {W : Fin K → I → ℂ} {G : E → E → ℂ} (hc : Common V W G)
    (k l : Fin K) (e f : E) :
    reference V W k l e f = (if k = l then (K:ℂ)⁻¹ else 0) * G e f := by
  exact reference_product_proof hc k l e f

theorem all_matrices [Fintype A] [Fintype E] [Fintype S] [DecidableEq A]
    {V : Split I A E} {W : Fin K → I → ℂ} {R : Recovery K A S} (h : Recovers V W R)
    (ρ : Matrix (Fin K) (Fin K) ℂ) (x y : Fin K) :
    throughDecoder V W R ρ x y = ρ x y := by
  exact all_matrices_proof h ρ x y

/-- Nonnegative saturated loss images have disjoint supports. -/
theorem disjoint_images (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Boson.Occ q N → ℂ}
    (h : Corrects (Boson.splitLoss q N 1) W) (eq : K*q = (q+N-2).choose (N-1))
    (hw : Equality.Nonnegative W) (k l : Fin K) (i j : Fin q) (ne : ¬ (i = j ∧ k = l))
    (Y : Boson.Occ q (N-1)) :
    Equality.annihilate (W k) i Y = 0 ∨ Equality.annihilate (W l) j Y = 0 := by
  exact disjoint_images_proof hq hN h eq hw k l i j ne Y

end ParticleLoss.Links
