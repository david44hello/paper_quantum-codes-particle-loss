/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rigidity.Model
import Mathlib.Tactic

/-! # Top modes in the one-body occupation basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rigidity
open Finset Matrix ParticleLoss.Boson ParticleLoss.Bound ParticleLoss.Spectral
open ParticleLoss.Number ParticleLoss.Occupation ParticleLoss.Okada
open scoped ComplexConjugate ComplexOrder
variable {q n N K : ℕ}

theorem eigen_coord {M : Matrix (Occ q 1) (Occ q 1) ℂ}
    (b : Module.Basis (Fin q) ℂ (Sector q 1)) (t : Fin q → ℝ)
    (ht : ∀ i, M *ᵥ b i = (t i : ℂ) • b i) (i : Fin q) (x : Sector q 1) :
    b.coord i (M *ᵥ x) = (t i : ℂ) * b.coord i x := by
  have he : (b.coord i).comp M.mulVecLin = (t i : ℂ) • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, mulVecLin_apply, ht, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    by_cases e : j = i <;> simp [e]
  exact LinearMap.congr_fun he x

theorem marked_span {M : Matrix (Occ q 1) (Occ q 1) ℂ}
    (b : Module.Basis (Fin q) ℂ (Sector q 1)) (t : Fin q → ℝ)
    (ht : ∀ i, M *ᵥ b i = (t i : ℂ) • b i) (r : ℝ) (S : Finset (Fin q))
    (hs : ∀ i, i ∈ S ↔ t i = r) :
    Module.End.eigenspace M.mulVecLin (r : ℂ) =
      Submodule.span ℂ (Set.range fun i : S => b i) := by
  apply le_antisymm
  · intro x hx
    have hx' := eigen_iff.mp hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · have he := eigen_coord b t ht i x
      rw [hx', map_smul, smul_eq_mul, Module.Basis.coord_apply] at he
      have hz : b.repr x i = 0 := by
        by_contra hne
        exact hi ((hs i).mpr (Complex.ofReal_injective (mul_right_cancel₀ hne he.symm)))
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply eigen_iff.mpr
    rw [ht, (hs i).mp i.property]

/-- Choose an orthonormal eigenbasis and identify exactly the indices with
eigenvalue r. This does not require r to be the largest eigenvalue. -/
theorem modes (M : Matrix (Occ q 1) (Occ q 1) ℂ) (h : M.IsHermitian) (r : ℝ) :
    ∃ b S, Diagonalizes M r b S := by
  let u := h.eigenvectorBasis.reindex (Sym.oneEquiv (α := Fin q)).symm
  let b : Module.Basis (Fin q) ℂ (Sector q 1) :=
    u.toBasis.map (WithLp.linearEquiv 2 ℂ (Sector q 1))
  let t := fun i : Fin q => h.eigenvalues (Sym.oneEquiv i)
  let S := univ.filter fun i => t i = r
  have hs (i : Fin q) : i ∈ S ↔ t i = r := by simp [S]
  have he (i : Fin q) : M *ᵥ b i = (t i : ℂ) • b i := by
    change M *ᵥ (u i).ofLp = (t i : ℂ) • (u i).ofLp
    rw [show u i = h.eigenvectorBasis (Sym.oneEquiv i) by
      exact OrthonormalBasis.reindex_apply _ _ _, h.mulVec_eigenvectorBasis]
    ext e
    simp [t, Complex.real_smul]
  refine ⟨b, S, ?_, fun i => ⟨t i,he i⟩, ?_, ?_⟩
  · intro i j
    change star (u i).ofLp ⬝ᵥ (u j).ofLp = _
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, u.inner_eq_ite]
  · intro i
    rw [hs, he]
    exact ⟨fun e => by rw [e],
      fun e => Complex.ofReal_injective (smul_left_injective ℂ (b.ne_zero i) e)⟩
  · have hi := b.linearIndependent.comp (fun i : S => i.val) Subtype.val_injective
    rw [mult, marked_span b t he r S hs]
    exact ((finrank_span_eq_card hi).trans (Fintype.card_coe S)).symm

end ParticleLoss.Rigidity
