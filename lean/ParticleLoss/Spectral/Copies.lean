/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Gram
public import ParticleLoss.Spectral.Swap
import Mathlib.Tactic

/-! # The nonzero Schmidt spectrum, with multiplicities -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

open Module.End

theorem copies_apply (M : Matrix E E ℂ) (x : Fin K × E → ℂ) (k : Fin K) (e : E) :
    (copies K M *ᵥ x) (k,e) = (M *ᵥ fun f => x (k,f)) e := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, copies, ite_mul]

theorem copies_iff (M : Matrix E E ℂ) (x : Fin K × E → ℂ) (z : ℂ) :
    x ∈ eigenspace (copies K M).mulVecLin z ↔
      ∀ k, (fun e => x (k,e)) ∈ eigenspace M.mulVecLin z := by
  simp only [eigen_iff, funext_iff, Prod.forall, copies_apply, Pi.smul_apply]

/-- The label slices identify the block eigenspace with a product. -/
def slices (K : ℕ) (M : Matrix E E ℂ) (z : ℂ) :
    eigenspace (copies K M).mulVecLin z ≃ₗ[ℂ] (Fin K → eigenspace M.mulVecLin z) where
  toFun x k := ⟨fun e => x.val (k,e), (copies_iff M x.val z).mp x.property k⟩
  invFun y := ⟨fun p => (y p.1).val p.2, (copies_iff M _ z).mpr fun k => (y k).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies_mult (K : ℕ) (M : Matrix E E ℂ) (z : ℂ) :
    mult (copies K M) z = mult M z * K := by
  rw [mult, (slices K M z).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm, mult]

theorem scaled_mult (M : Matrix E E ℂ) (z : ℂ) (hp : 0 < K) :
    mult ((K : ℂ)⁻¹ • M) (z / K) = mult M z := by
  have hn : (K : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
  have he : eigenspace ((K : ℂ)⁻¹ • M).mulVecLin (z / K) = eigenspace M.mulVecLin z := by
    ext x
    rw [eigen_iff, eigen_iff, smul_mulVec, div_eq_mul_inv, mul_comm z, mul_smul]
    exact (smul_right_injective _ hn).eq_iff
  rw [mult, he, mult]

/-- The normalized survivor spectrum repeats each nonzero eigenvalue of
the common marginal K times, divided by K. This holds without equality in the bound. -/
theorem nonzero_spectrum (hc : Common V W G) (hp : 0 < K) (z : ℂ) (hz : z ≠ 0) :
    mult (rho V W) (z / K) = mult (copies K (Matrix.of G)) z ∧
    mult (rho V W) (z / K) = mult (Matrix.of G) z * K := by
  rw [rho, scaled_mult _ _ hp, ← (gram hc).1, swap_mult _ _ hz, (gram hc).2,
    copies_mult, copies_mult, transpose_mult]
  exact ⟨rfl,rfl⟩

end ParticleLoss.Spectral
