/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rigidity.Compare
import Mathlib.Tactic

/-! # Uniform marginals and physical annihilation Gram at equality -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rigidity
open Finset Matrix ParticleLoss.Boson ParticleLoss.Bound ParticleLoss.Spectral
open ParticleLoss.Number ParticleLoss.Occupation ParticleLoss.Okada
open scoped ComplexConjugate ComplexOrder
variable {q n N K : ℕ}

/-- A trace-one matrix with a full eigenspace is the uniform state. -/
theorem uniform {E : Type} [Fintype E] [DecidableEq E] (M : Matrix E E ℂ)
    (ht : trace M = 1) (z : ℂ) (hm : mult M z = Fintype.card E) :
    M = (Fintype.card E : ℂ)⁻¹ • (1 : Matrix E E ℂ) := by
  have he : Module.End.eigenspace M.mulVecLin z = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact hm
  have hM : M = z • 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [smul_mulVec, one_mulVec]
    exact eigen_iff.mp (show Pi.single i 1 ∈ Module.End.eigenspace M.mulVecLin z by
      rw [he]; exact Submodule.mem_top)
  rw [hM, trace_smul, trace_one, smul_eq_mul] at ht
  rw [hM, eq_inv_of_mul_eq_one_left ht]

/-- Both conclusions of balance from the spectral and number-operator argument. -/
theorem balance (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) (eq : K * q = (q+N-2).choose (N-1)) :
    Common (splitLoss q N 1) W (fun i j => if i = j then (q:ℂ)⁻¹ else 0) ∧
    (K:ℂ)⁻¹ • survivorSum (splitLoss q N 1) W =
      (Fintype.card (Occ q (N-1)) : ℂ)⁻¹ • (1 : Matrix (Occ q (N-1)) (Occ q (N-1)) ℂ) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  have heq : K * q = dimSym q (n+1) := by
    rw [eq, dimSym, show q+(n+2)-2 = q+(n+1)-1 by omega, show n+2-1 = n+1 by omega]
  obtain ⟨G,hc⟩ := recovery_common h
  have hv := normalized_split (q := q) (N := n+2) (t := 1) (by omega)
  obtain ⟨hg,ht,_,hs⟩ := states hv h.1 hc (code_pos hq heq)
  obtain ⟨r,hr,_⟩ := highest_exists _ hg ht
  obtain ⟨hm,hd⟩ := full hq (by omega : 2 ≤ n+1) hc heq r hr
  have hg' := uniform _ ht (r : ℂ) (hm.trans (one_card q).symm)
  rw [one_card] at hg'
  have env : G = (fun i j => if i = j then (q:ℂ)⁻¹ else 0) := by
    funext i j
    change Matrix.of G i j = _
    rw [hg', Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  refine ⟨env ▸ hc, ?_⟩
  exact uniform _ hs ((r : ℂ) / K) (hd.trans (sector_card q (n+1)).symm)

/-- The Gram identity for the physical annihilation amplitudes in any code basis. -/
theorem gram (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) (eq : K * q = (q+N-2).choose (N-1))
    (k l : Fin K) (i j : Fin q) :
    (∑ Y, conj (Equality.annihilate (W k) i Y) * Equality.annihilate (W l) j Y) =
      if i = j ∧ k = l then (N:ℂ) / q else 0 := by
  have mode_inj : Function.Injective (Equality.mode (q := q)) := Sym.oneEquiv.injective
  have hkl := (balance hq hN h eq).1 l k (Equality.mode j) (Equality.mode i)
  have hs : (∑ Y, conj (Equality.annihilate (W k) i Y) * Equality.annihilate (W l) j Y) =
      (N:ℂ) * marginal (splitLoss q N 1 (W l)) (splitLoss q N 1 (W k))
        (Equality.mode j) (Equality.mode i) := by
    rw [marginal, Finset.mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [Equality.annihilate, Equality.annihilate, map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      Complex.ofReal_natCast, mul_comm (conj _)]
  rw [hs, hkl]
  simp only [mode_inj.eq_iff, eq_comm (a := j) (b := i), eq_comm (a := l) (b := k)]
  by_cases e : i = j <;> by_cases f : k = l <;> simp [e, f, div_eq_mul_inv]

end ParticleLoss.Rigidity
