/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Perfect quantum codes against particle loss from nested designs

Full main-theorem comparison target covering Theorems 1, 2, 3, 4, Corollary 5,
Theorem 6(i)–(ii), Lemma 7, and Theorem 8 of version 4 of the paper.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss
open scoped ComplexConjugate

def scale (m : ℕ) : ℂ := (Real.sqrt (m : ℝ) : ℂ)⁻¹

variable {I A E S : Type} {K : ℕ}

abbrev Split (I A E : Type) := (I → ℂ) → A → E → ℂ
abbrev Recovery (K : ℕ) (A S : Type) := S → Fin K → A → ℂ

def encode (W : Fin K → I → ℂ) (x : Fin K → ℂ) (B : I) : ℂ :=
  ∑ k, x k * W k B

def Orth [Fintype I] (W : Fin K → I → ℂ) : Prop :=
  ∀ k l, (∑ B, W k B * conj (W l B)) = if k = l then 1 else 0

def marginal [Fintype A] (X Y : A → E → ℂ) (e f : E) : ℂ :=
  ∑ a, X a e * conj (Y a f)

def Common [Fintype A] (V : Split I A E) (W : Fin K → I → ℂ) (G : E → E → ℂ) : Prop :=
  ∀ k l e f, marginal (V (W k)) (V (W l)) e f = if k = l then G e f else 0

def decode [Fintype A] (R : Recovery K A S) (v : A → E → ℂ)
    (s : S) (j : Fin K) (e : E) : ℂ :=
  ∑ a, R s j a * v a e

def TP [Fintype S] [DecidableEq A] (R : Recovery K A S) : Prop :=
  ∀ a b, (∑ s, ∑ j, R s j a * conj (R s j b)) = if a = b then 1 else 0

/-- The operation on the survivors preserves trace, and after summing
both inaccessible registers it restores each logical matrix unit. -/
def Recovers [Fintype A] [Fintype E] [Fintype S] [DecidableEq A]
    (V : Split I A E) (W : Fin K → I → ℂ) (R : Recovery K A S) : Prop :=
  TP R ∧ ∀ k l x y, (∑ s, ∑ e, decode R (V (W k)) s x e *
    conj (decode R (V (W l)) s y e)) = if x = k ∧ y = l then 1 else 0

def Corrects [Fintype I] [Fintype A] [Fintype E] [DecidableEq A]
    (V : Split I A E) (W : Fin K → I → ℂ) : Prop :=
  Orth W ∧ ∃ (S : Type) (_ : Fintype S) (R : Recovery K A S), Recovers V W R

namespace Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E : Type} {K : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

/-- Survivor marginal for a split pure state, before any further trace. -/
def output (X : A → E → ℂ) : Matrix A A ℂ :=
  Matrix.of X * (Matrix.of X)ᴴ

/-- The survivor output for the unnormalized code projector. -/
def survivorSum (V : Split I A E) (W : Fin K → I → ℂ) : Matrix A A ℂ :=
  ∑ k, output (V (W k))

end Bound

namespace Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- Bosonic occupation vectors as multisets of mode labels. -/
abbrev Occ (q n : ℕ) := Sym (Fin q) n

/-- The number of ways of selecting particles of the specified modes. -/
def ways (B Z : Multiset (Fin q)) : ℕ :=
  ∏ i, (B.count i).choose (Z.count i)

def coeff (n m : ℕ) (B T : Multiset (Fin q)) : ℂ :=
  (Real.sqrt (ways B T : ℝ) : ℂ) * scale (n.choose m)

/-- Remove Z from B, leaving T. The coefficient includes the factorial
for repeated occupation in every mode. -/
def cut (q n m r : ℕ) (Z : Occ q r) : Matrix (Occ q m) (Occ q n) ℂ :=
  Matrix.of fun T B => if Z.toMultiset + T.toMultiset = B.toMultiset then
    coeff n m B.toMultiset T.toMultiset else 0

/-- The two output indices represent the survivor and the environment.
This is independent of the chosen code. -/
def splitLoss (q N t : ℕ) : Split (Occ q N) (Occ q (N-t)) (Occ q t) :=
  fun v Y T => ∑ B, cut q N t (N-t) Y T B * v B

/-- Theorem 3 for unrestricted bosons. -/
theorem boson_bound (hq : 1 ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Occ q N → ℂ} (h : Corrects (splitLoss q N t) W) :
    K * (q+t-1).choose t ≤ (q+(N-t)-1).choose (N-t) := by
  sorry

end Boson

namespace Binary

abbrev H (n : ℕ) := Boson.Occ 2 n → ℂ

end Binary

namespace SpinLink
open ParticleLoss.Binary
variable {N : ℕ}

/-- Theorem 2: an exact two-mode code with logical dimension N/2 exists
precisely at two, four and six particles for N at least two. -/
theorem attainment (hN : 2 ≤ N) :
    (∃ K, 2*K = N ∧ ∃ W : Fin K → H N, Corrects (Boson.splitLoss 2 N 1) W) ↔
    N = 2 ∨ N = 4 ∨ N = 6 := by
  sorry

end SpinLink

namespace Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

abbrev Sector (q m : ℕ) := { B : Finset (Fin q) // B.card = m }

/-- A block not in the design is uncoloured. A block in it carries
exactly one logical label. No count or decoding law is assumed. -/
structure Design (q N t K : ℕ) where
  modes : N ≤ q
  loss : 1 ≤ t
  half : 2*t ≤ N
  color : Sector q N → Option (Fin K)
  local_unique : ∀ (k : Fin K) (T : Sector q t),
    ∃! B : Sector q N, color B = some k ∧ T.val ⊆ B.val
  global_unique : ∀ Y : Sector q (N-t),
    ∃! p : Fin K × Sector q N, color p.2 = some p.1 ∧ Y.val ⊆ p.2.val

def blocks (D : Design q N t K) : Finset (Sector q N) :=
  univ.filter fun B => D.color B ≠ none

def classBlocks (D : Design q N t K) (k : Fin K) : Finset (Sector q N) :=
  univ.filter fun B => D.color B = some k

def parent (D : Design q N t K) (k : Fin K) (T : Sector q t) : Sector q N :=
  (D.local_unique k T).choose

def survivor (D : Design q N t K) (k : Fin K) (T : Sector q t) : Sector q (N-t) :=
  ⟨(parent D k T).val \ T.val, by
    have h : T.val ⊆ (parent D k T).val := (D.local_unique k T).choose_spec.1.2
    rw [card_sdiff_of_subset h, (parent D k T).property, T.property]⟩

/-- The order is survivors first, followed by the lost modes, each
in increasing order. Each crossing contributes a fermion sign. -/
def sign (fermion : Bool) (Y : Sector q (N-t)) (T : Sector q t) : ℂ :=
  if fermion then (-1 : ℂ) ^ ((Y.val ×ˢ T.val).filter fun p => p.2 < p.1).card else 1

/-- A union of size N represents a disjoint split, and in that case is
the only possible input occupation. This map is independent of the design. -/
def splitLoss (q N t : ℕ) (fermion : Bool) :
    Split (Sector q N) (Sector q (N-t)) (Sector q t) := fun v Y T =>
  if h : (Y.val ∪ T.val).card = N then
    v ⟨Y.val ∪ T.val, h⟩ * sign (N := N) fermion Y T * scale (N.choose t)
  else 0

def Phases (D : Design q N t K) (ω : Sector q N → ℂ) : Prop :=
  ∀ B ∈ blocks D, ω B * conj (ω B) = 1

def word (D : Design q N t K) (ω : Sector q N → ℂ) (k : Fin K) (B : Sector q N) : ℂ :=
  if D.color B = some k then ω B * scale (classBlocks D k).card else 0

def eta (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool)
    (k : Fin K) (T : Sector q t) : ℂ :=
  ω (parent D k T) * sign (N := N) fermion (survivor D k T) T

/-- The syndrome is the first index of the recovery, and the logical
output is the second. Regarded as a single matrix this is the decoder U. -/
def decoder (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool) :
    Recovery K (Sector q (N-t)) (Sector q t) := fun T k Y =>
  if Y = survivor D k T then conj (eta D ω fermion k T) else 0

/-- Both unitary identities for the phase-corrected permutation U (Theorem 4). -/
theorem unitary (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    TP (decoder D ω fermion) ∧ ∀ T S k l,
      (∑ Y, decoder D ω fermion T k Y * conj (decoder D ω fermion S l Y)) =
        if k = l ∧ T = S then 1 else 0 := by
  sorry

/-- Recovery after discarding the syndrome, on all matrix units (Theorem 4). -/
theorem recover (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Recovers (splitLoss q N t fermion) (word D ω) (decoder D ω fermion) := by
  sorry

/-- Theorem 4: perfect correction in both square-free sectors. -/
theorem nested_code (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Corrects (splitLoss q N t fermion) (word D ω) ∧
    K * q.choose t = q.choose (N-t) := by
  sorry

/-- Every unit vector in the encoded space has the uniform marginal (Corollary 5). -/
theorem superposition_marginal (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (x : Fin K → ℂ)
    (hx : (∑ k, x k * conj (x k)) = 1) (T S : Sector q t) :
    let v := splitLoss q N t fermion (encode (word D ω) x)
    marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  sorry

end Nested

namespace SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- Theorem 3 for fermions and hard-core bosons. -/
theorem square_free_bound (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    (h : Corrects (splitLoss q N t fermion) W) :
    K * q.choose t ≤ q.choose (N-t) := by
  sorry

end SquareFree

namespace Polarization
open Finset Nested
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A]

/-- A basis W represents its span by all linear combinations. Unit norm
is tested on the physical input. No recovery is assumed here. -/
def SameMarginal (V : Split I A E) (W : Fin K → I → ℂ) (G : E → E → ℂ) : Prop :=
  ∀ x, (∑ i, encode W x i * conj (encode W x i)) = 1 →
    ∀ e f, marginal (V (encode W x)) (V (encode W x)) e f = G e f

/-- Corollary 5, upper bound for any subspace presented by an orthonormal
basis, including dimension zero. -/
theorem marginal_bound (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Sector q N → ℂ} {G : Sector q t → Sector q t → ℂ}
    (ho : Orth W) (h : SameMarginal (splitLoss q N t true) W G) :
    K * q.choose t ≤ q.choose (N-t) := by
  sorry

end Polarization

namespace Progression
open Finset Nested
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

def modulus (N : ℕ) : ℕ := (range N).lcm Nat.succ

/-- For strengths 1 through N−1 the part containing B is a Steiner
system. The parts at the next lower strength partition each such system. -/
structure Resolution (q N : ℕ) where
  part : ℕ → Sector q N → Finset (Sector q N)
  own : ∀ r, 1 ≤ r → r < N → ∀ B, B ∈ part r B
  same : ∀ r, 1 ≤ r → r < N → ∀ B C, C ∈ part r B → part r C = part r B
  refine : ∀ r, 1 ≤ r → r+1 < N → ∀ B, part r B ⊆ part (r+1) B
  steiner : ∀ r, 1 ≤ r → r < N → ∀ B, ∀ T : Sector q r,
    ∃! C, C ∈ part r B ∧ T.val ⊆ C.val

/-- Explicit external input from Peter Keevash, The existence of designs II,
arXiv:1802.05900v1, page 3, Theorem 1.3 and the preceding definition. -/
def CompleteResolutionInput (N : ℕ) : Prop :=
  ∃ q₀, ∀ q : ℕ, q₀ < q → Nat.ModEq (modulus N) q N → Nonempty (Resolution q N)

/-- A maximum is witnessed by an encoder and bounds all competing encoders. -/
def Maximum (q N t : ℕ) (fermion : Bool) (K : ℕ) : Prop :=
  (∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W) ∧
  ∀ L, ∀ W : Fin L → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W → L ≤ K

/-- Theorem 1, exact part, and attainment in Corollary 5.
The only design existence input is Keevash's Theorem 1.3. -/
theorem progression (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    ∃ q₀, ∀ q : ℕ, q₀ < q → Nat.ModEq (modulus N) q N →
    ∃ K, 0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
      (∀ fermion, Maximum q N t fermion K) ∧
      ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
        ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
        ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
        marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  sorry

end Progression

namespace Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

/-- The same upper and lower estimates apply to all three choices. -/
inductive Kind where
  | fermion
  | hardCore
  | boson

def realizable (q N t : ℕ) (kind : Kind) (K : ℕ) : Prop :=
  match kind with
  | .fermion => ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W
  | .hardCore => ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t false) W
  | .boson => ∃ W : Fin K → Boson.Occ q N → ℂ, Corrects (Boson.splitLoss q N t) W

def optimum (q N t : ℕ) (kind : Kind) (K : ℕ) : Prop :=
  realizable q N t kind K ∧ ∀ J, realizable q N t kind J → J ≤ K

def shift (N : ℕ) : ℕ := modulus N + N

def leading (q N t : ℕ) : ℝ :=
  (t.factorial : ℝ) / (N-t).factorial * (q : ℝ)^(N-2*t)

/-- Explicit constant independent of the mode count and sector. -/
def errorConstant (N t : ℕ) : ℝ :=
  ((N-2*t : ℕ) : ℝ) * shift N * 2^(N-2*t)

/-- Theorem 1, equation (2). Given the explicit complete resolution
input, all sufficiently large integers qualify, with a single rate for
fermions, hard-core bosons and unrestricted bosons. -/
theorem all_integers (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    0 < errorConstant N t ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ < q → ∀ kind : Kind,
      ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < leading q N t ∧
        |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  sorry

end Rates

namespace Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

def mode (i : Fin q) : Occ q 1 := Sym.mk {i} (by simp)

/-- Unnormalized annihilation in a named mode, retaining all survivor labels. -/
def annihilate (v : Occ q N → ℂ) (i : Fin q) (Y : Occ q (N-1)) : ℂ :=
  (Real.sqrt (N:ℝ) : ℂ) * splitLoss q N 1 v Y (mode i)

/-- The whole orthonormal basis uses a single mode labelling. -/
def Nonnegative (W : Fin K → Occ q N → ℂ) : Prop :=
  ∀ k B, ∃ x : ℝ, 0 ≤ x ∧ W k B = (x : ℂ)

variable {W : Fin K → Occ q N → ℂ}

/-- Theorem 8: no saturated unrestricted one-loss bosonic code for N ≥ 5, q ≥ 2
admits an orthonormal code basis whose coefficients in a common Fock basis are all nonnegative. -/
theorem nonnegative_obstruction (hq : 2 ≤ q) (hN : 5 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) : ¬ Nonnegative W := by
  sorry

end Equality

namespace Rigidity
open Finset Matrix ParticleLoss.Boson ParticleLoss.Bound
open scoped ComplexConjugate
variable {q n N K : ℕ}

/-- Lemma 7: balance at equality (both uniform 1-body and survivor states). -/
theorem balance (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) (eq : K * q = (q+N-2).choose (N-1)) :
    Common (splitLoss q N 1) W (fun i j => if i = j then (q:ℂ)⁻¹ else 0) ∧
    (K:ℂ)⁻¹ • survivorSum (splitLoss q N 1) W =
      (Fintype.card (Occ q (N-1)) : ℂ)⁻¹ • (1 : Matrix (Occ q (N-1)) (Occ q (N-1)) ℂ) := by
  sorry

/-- Lemma 7: physical annihilation Gram matrix at equality. -/
theorem gram (hq : 1 ≤ q) (hN : 3 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) (eq : K * q = (q+N-2).choose (N-1))
    (k l : Fin K) (i j : Fin q) :
    (∑ Y, conj (Equality.annihilate (W k) i Y) * Equality.annihilate (W l) j Y) =
      if i = j ∧ k = l then (N:ℂ) / q else 0 := by
  sorry

end Rigidity

namespace Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- A class may be empty. A block is a set of modes. -/
abbrev Blocks (q K : ℕ) := Fin K → Finset (Fin q) → Prop

def Packing (D : Blocks q K) : Prop :=
  ∀ k B C, D k B → D k C → ∀ i, i ∈ B → i ∈ C → B = C

/-- Each t-set occurs in a unique labelled block of size b. -/
def Steiner (D : Blocks q K) (b t : ℕ) : Prop :=
  ∀ A : Finset (Fin q), A.card = t →
    ∃! p : Fin K × Finset (Fin q), D p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2

structure Uniform (D : Blocks q K) (b t : ℕ) : Prop where
  size : ∀ k B, D k B → B.card = b
  packing : Packing D
  steiner : Steiner D b t

def Through (D : Blocks q K) (b : ℕ) (i : Fin q) (k : Fin K) : Prop :=
  ∃ B, D k B ∧ B.card = b ∧ i ∈ B

abbrev Supports (q K : ℕ) := Fin K → Multiset (Fin q) → Prop

/-- A triple or a tripled mode missed by the class. -/
def cubic (D : Blocks q K) : Supports q K := fun k X =>
  (∃ B, D k B ∧ X = B.val) ∨
  ∃ i, ¬ Through D 3 i k ∧ X = Multiset.replicate 3 i

open scoped Classical in
/-- The coefficient is the square root of the fraction of modes covered
by this term. The occupation multiplicities are supplied by the support. -/
def word (N : ℕ) (P : Supports q K) (k : Fin K) (B : Occ q N) : ℂ :=
  if P k B.toMultiset then (Real.sqrt (B.toMultiset.toFinset.card : ℝ) : ℂ) * scale q else 0

def decoder (N : ℕ) (e : Fin K × Occ q 1 ≃ Occ q (N-1)) :
    Recovery K (Occ q (N-1)) (Occ q 1) :=
  fun T k Y => if Y = e (k,T) then 1 else 0

/-- Full claim for a specified support, including the inverse labelling
decoder and its action on the actual occupation split. -/
def Attains (N : ℕ) (P : Supports q K) : Prop :=
  Nonnegative (word N P) ∧ Corrects (splitLoss q N 1) (word N P) ∧
  K*q = (q+N-2).choose (N-1) ∧
  ∃ e : Fin K × Occ q 1 ≃ Occ q (N-1),
    (∀ k Y T, splitLoss q N 1 (word N P k) Y T = if Y = e (k,T) then scale q else 0) ∧
    Recovers (splitLoss q N 1) (word N P) (decoder N e)

/-- A nonnegative witness and an upper bound for every correcting encoder,
with no sign condition on competitors. -/
def Optimal (q N K : ℕ) : Prop :=
  (∃ W : Fin K → Occ q N → ℂ, Nonnegative W ∧ Corrects (splitLoss q N 1) W) ∧
  ∀ J, ∀ V : Fin J → Occ q N → ℂ, Corrects (splitLoss q N 1) V → J ≤ K

end Families

namespace HananiComplete
open Finset Families
variable {q : ℕ}

/-- Theorem 6(i): optimal unrestricted three-boson one-loss codes at every
admissible order q ≥ 3, q ≡ 1, 3 (mod 6), q ∉ {7, 13}. Proved unconditionally. -/
theorem three_particles (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  sorry

end HananiComplete

namespace CompleteFour
open Families

/-- Theorem 6(ii): optimal unrestricted four-boson one-loss codes at every
admissible even order q ≥ 2 with 3 ∤ q. Proved unconditionally. -/
theorem optimal {q : ℕ} (hq : 2 ≤ q) (he : Even q) (hd : ¬ 3 ∣ q) :
    Optimal q 4 ((q+1)*(q+2)/6) := by
  sorry

end CompleteFour

end ParticleLoss
