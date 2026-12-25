# Reading the particle-loss proofs

Write N for the particle count, q for the mode count and t for the number of lost particles. The square-free sectors are fermions and hard-core bosons. In these sectors each mode contains at most one particle. Unrestricted bosons allow repeated occupations.

The comments above the compared theorems identify their intended paper results; the Lean statements specify the complete hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The fifteen compared statements

The [independent statement module](RegistryChallenge.lean) defines the occupation coordinates, loss amplitudes, orthonormality, recovery, nested Steiner designs, complete resolutions, annihilation operators, and nonnegativity predicates, and poses **15 compared theorems** matching `comparator.json` and `PrintAxioms.lean` (13 unconditional and 2 taking Keevash's complete resolution theorem `CompleteResolutionInput N` as an explicit typed hypothesis):

- **Theorem 1 (conditional on `CompleteResolutionInput N`):** `ParticleLoss.Progression.progression` (exact arithmetic-progression maximum dimension and uniform-marginal fermionic attainment for Corollary 5) and `ParticleLoss.Rates.all_integers` (all-integer relative asymptotic across all three sectors with explicit constant `errorConstant N t`).
- **Theorem 2 (unconditional):** `ParticleLoss.SpinLink.attainment` (for N ≥ 2 bosons in two modes under one loss, a code of unrounded dimension K with 2K = N exists if and only if N ∈ {2, 4, 6}; combined with `Boson.boson_bound`, this gives the strict inequality K_B < N/2 for every even N ≥ 8).
- **Theorem 3 (unconditional):** `ParticleLoss.Boson.boson_bound` (q ≥ 1, 1 ≤ t, 2t ≤ N) and `ParticleLoss.SquareFree.square_free_bound` (q ≥ N, 1 ≤ t, 2t ≤ N).
- **Theorem 4 (unconditional, taking a nested design `Design q N t K` with q ≥ N, 1 ≤ t, 2t ≤ N and unit block phases as theorem data):** `ParticleLoss.Nested.nested_code` (dimension K satisfying K · binom(q, t) = binom(q, N − t)), `ParticleLoss.Nested.unitary`, and `ParticleLoss.Nested.recover`.
- **Corollary 5 (unconditional upper bound and nested-design marginal; progression attainment is covered under Theorem 1):** `ParticleLoss.Nested.superposition_marginal` (uniform t-body marginal on every unit superposition in a nested design code) and `ParticleLoss.Polarization.marginal_bound` (common-marginal upper bound K · binom(q, t) ≤ binom(q, N − t)).
- **Theorem 6 (unconditional, including full Lean proofs of the underlying Kirkman, Hanani, and resolvable Steiner quadruple design existence theorems):** `ParticleLoss.HananiComplete.three_particles` (N = 3, optimum (q+1)/2 for q ≥ 3, q ≡ 1 or 3 mod 6, q ∉ {7, 13}) and `ParticleLoss.CompleteFour.optimal` (N = 4, optimum (q+1)(q+2)/6 for even q ≥ 2, 3 ∤ q).
- **Lemma 7 (unconditional, q ≥ 1, N ≥ 3):** `ParticleLoss.Rigidity.balance` and `ParticleLoss.Rigidity.gram`.
- **Theorem 8 (unconditional, q ≥ 2, N ≥ 5):** `ParticleLoss.Equality.nonnegative_obstruction` (no saturated one-loss unrestricted bosonic code admits an orthonormal code basis whose coefficients in a common Fock basis are all nonnegative).

The [solution module](RegistrySolution.lean) imports the proofs from `ParticleLoss`. The 15 open proof slots in `RegistryChallenge.lean` mark the targets for `lake comparator`.

In Theorem 2, the upper bound 2K ≤ N is proved in `ParticleLoss.Boson.boson_bound` ([Boson](ParticleLoss/Boson/Statements.lean)), and the equality test uses 2K = N before rounding. For example, a [four-dimensional code for nine particles](ParticleLoss/Spin/Statements.lean) attains the integer part of 9/2 while failing 2K = 9. The [proof notes](AUDIT_NOTES.md) explain the two counts that exclude equality at eight particles and beyond.

## What the decoder receives

Each codeword assigns a complex amplitude to every possible input occupation. Splitting the state produces two indices, one for the survivors and one for the lost particles. In [Channel](ParticleLoss/Channel.lean), the recovery array has an outcome index, a logical output index and a survivor index. The recovery matrices have no lost-particle input; the recovery identity traces out both the inaccessible environment and the recovery Kraus register. Requiring the identity on every logical matrix unit preserves the off-diagonal terms as well as the diagonal ones.

- [AllLosses](ParticleLoss/AllLosses/Statements.lean) shows that both reduced states have trace one for every loss count from zero through N. Input-sector stability suffices for invariance of the coherent information.
- [SquareFree](ParticleLoss/SquareFree/Statements.lean) and [Boson](ParticleLoss/Boson/Statements.lean) give the dimension bound of Theorem 3 when 1 ≤ t and 2t ≤ N. In the square-free models q ≥ N, and in the unrestricted model q ≥ 1. The dimension of the code times the dimension of the lost sector cannot exceed the dimension of the survivor sector.
- [Nested](ParticleLoss/Nested/Statements.lean) proves Theorem 4. Each survivor identifies one parent block, and hence one logical class and one set of lost modes. The inverse lookup removes the phase and the fermionic sign when present. The proof gives a unitary on the whole survivor space and recovery after the syndrome is discarded.

## Which design results are needed

| Claim | Scope of the proof |
| --- | --- |
| Theorem 1, exact part, and attainment in Corollary 5 | For 1 ≤ t and 2t < N, [Progression](ParticleLoss/Progression/Statements.lean) takes complete resolution existence for the fixed N. At sufficiently large q congruent to N modulo the least common multiple of 1 through N, the two square-free maxima equal binom(q, N−t) / binom(q, t). The fermionic code gives a uniform loss marginal on every unit vector in its image. |
| Theorem 1, all sufficiently large integer q | With the same input and range, [Rates](ParticleLoss/Rates/Statements.lean) bounds the relative error in all three sectors by a constant divided by q. The leading term is t! q^(N−2t) / (N−t)!. Independently, [Growth](ParticleLoss/Growth/Statements.lean) proves the exponent N−2t with a smaller lower constant. |
| Theorem 6(i), three particles | [HananiComplete](ParticleLoss/HananiComplete/Statements.lean) proves the nonnegative construction, decoder and optimum (q+1)/2 for q ≥ 3 congruent to 1 or 3 modulo 6 except 7 and 13. [ThreeRates](ParticleLoss/ThreeRates/Statements.lean) also proves the three-particle progression and rate without the general existence input. |
| Theorem 6(ii), four particles | [CompleteFour](ParticleLoss/CompleteFour/Proof.lean) proves the unrestricted optimum (q+1)(q+2)/6 for even q ≥ 2 coprime to three. At q congruent to 4 or 8 modulo 12, both square-free optima equal binom(q,3) / q. For every q ≥ 4 the relative error is at most 17/q in all three sectors. |
| Lemma 7 and Theorem 8 | [Rigidity](ParticleLoss/Rigidity/Balance.lean) proves uniformity of the two marginals at equality for N ≥ 3. The [nonnegative-basis obstruction](ParticleLoss/Equality/Obstruction.lean) applies for N ≥ 5 and q ≥ 2 (ruling out any saturated code with an orthonormal code basis having nonnegative coefficients in a common Fock basis). Neither needs a design-existence input. |

The general [complete-resolution hypothesis](ParticleLoss/Progression/Model.lean) encodes the statement of [Keevash, The existence of designs II, Theorem 1.3](https://arxiv.org/pdf/1802.05900v1#page=3); its proof is supplied externally and provides no numerical threshold. It is the only outside mathematical result assumed in the main conclusions above.

The library proves the three- and four-particle constructions, including the design results cited in the paper. For four particles, [eleven finite embeddings](AUDIT_NOTES.md#design-inputs) start an induction that produces augmented resolutions. Doubling gives ordinary resolutions, including the additional residue 8 modulo 12. A separate pair handles q = 2. In each part of Theorem 6 a code with nonnegative coefficients attains the bound against arbitrary competing codes.

## Companion declaration counts and earlier reductions

The [proof steps](PROOF_STEPS.tsv) give results by passage. The [declaration map](CLAIM_MAP.tsv) records 1,069 mapped declarations, of which 1,041 are marked `PROVED` and 28 are marked `PROVED GIVEN`, including intermediate implications whose Lean types take explicit design hypotheses (for instance, `SevenOrders.start`, `SevenOrders.propagate`, and `Families.three_particles`). In particular, the companion library preserves an earlier conditional four-particle reduction (`MatchedFifty`, `CLAIM_MAP.tsv:1032`) that assumes five finite embeddings including `(16,38)`. As documented in [AUDIT_NOTES.md](AUDIT_NOTES.md), the final unconditional four-particle proof (`ParticleLoss.CompleteFour.optimal`) bypasses `(16,38)` via `LargerParents` rather than discharging `(16,38)` separately; accordingly, while the ultimate four-particle results are unconditional, not every hypothesis of every earlier intermediate reduction in the companion library is separately proved (clarifying the summary phrasing in the published version 4 manuscript footnote). To determine which hypotheses any companion declaration takes, read its Lean type alongside the axiom report.

## Memory use

A separate one-thread build of [the search on thirteen points](ParticleLoss/Thirteen/Second.lean) reached 6,519 MiB of resident memory. The [Decade](ParticleLoss/Decade/Statements.lean) build batch reached 6,490,736 KiB. The largest resident set in the module replay was 7,879,956 KiB for Thirteen.Second. During the separate full-export checks, con-ron reached 9,676,988 KiB. These measurements cover individual processes. Peak memory on another system or with several compilation jobs can be higher.

## Checking the scope and verification history

The [verification command](README.md#how-to-verify) checks the source list and the logical dependencies of every mapped declaration. After the build, `lake env lean PrintAxioms.lean` displays all 15 compared headline types and their axiom lists. A hypothesis such as complete resolution existence appears in the type even when the list contains only standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Expanded 15-theorem comparison (registry snapshot)

With Lean 4.35.0 and Mathlib v4.35.0, this registry snapshot expands `RegistryChallenge.lean`, `PrintAxioms.lean`, and `comparator.json` to compare all 15 main statements above via `lake comparator --config=comparator.json` (and standalone `nanoda` 0.4.32 / hosted preflight verification), and splits the 94-point lookup table `ParticleLoss/NinetyFourLink/Model.lean` across `ModelData.lean` and `Model.lean` so every Lean source file stays below the 10,000-line source limit without changing any mathematical definition or proof.

### Historical single-target and full-library replay records (preprint v2–v4)

On the earlier v2–v4 library snapshot (where `RegistryChallenge.lean` compared only the single two-mode equality target `SpinLink.attainment` and `PrintAxioms.lean` probed ten headline statements):

- Both `lake comparator --config=comparator.json` and its `--paranoid` mode passed for `SpinLink.attainment` (using Lean's default kernel, the paranoid Lean checker, lean4lean in import mode, bundled NanoDa 0.4.19, con-leche and con-ron in verified mode, and later standalone NanoDa 0.4.32). The single-target solution export contained 21,026 declaration records.
- The [replay script](scripts/kernel_replay.sh) checked all 853 compiled library modules individually and a shared full-library export of 74,668 declaration records covering all 11,602 distinct requested names (including all 1,069 mapped declarations). Lean's default kernel, lean4lean (74,665 declarations, treating the four quotient records as one), and bundled NanoDa 0.4.19 (77,266 declarations, no typechecker errors) accepted the export, and separate longer runs of `leanchecker-paranoid --from-export` (2,771 s), con-leche in verified mode (3,015 s), and con-ron in verified mode (3,879 s) accepted the identical SHA-256 export file (the supplied script retains its 2,400-second limit per invocation).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
