# Reading the particle-loss proofs

Write N for the particle count, q for the mode count and t for the number of lost particles. The square-free sectors are fermions and hard-core bosons. In these sectors each mode contains at most one particle. Unrestricted bosons allow repeated occupations.

## The two-mode classification

The single comparison target is [SpinLink.attainment](ParticleLoss/SpinLink/Bounds.lean), the equality classification in Theorem 2. Let N ≥ 2 particles occupy two modes. A code of dimension K satisfying 2K = N and correcting one loss exists if and only if N is 2, 4 or 6. The [independent statement](RegistryChallenge.lean) defines the occupation coordinates, loss amplitudes, orthonormality and recovery. Its single open proof marks the question for the comparator. The [solution](RegistrySolution.lean) imports the proof. No external design theorem enters this result.

The upper bound 2K ≤ N is a separate [dimension result](ParticleLoss/Boson/Statements.lean). The equality test uses 2K = N before rounding. For example, a [four-dimensional code for nine particles](ParticleLoss/Spin/Statements.lean) attains the integer part of 9/2. It cannot satisfy 2K = 9. The [proof notes](AUDIT_NOTES.md) explain the two counts that exclude equality at eight particles and beyond.

## What the decoder receives

Each codeword assigns a complex amplitude to every possible input occupation. Splitting the state produces two indices, one for the survivors and one for the lost particles. In [Channel](ParticleLoss/Channel.lean), the recovery array has an outcome index, a logical output index and a survivor index. Only the recovery identity sums over the lost particles. Requiring the identity on every logical matrix unit preserves the off-diagonal terms as well as the diagonal ones.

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
| Lemma 7 and Theorem 8 | [Rigidity](ParticleLoss/Rigidity/Balance.lean) proves uniformity of the two marginals at equality for N ≥ 3. The [nonnegative-basis obstruction](ParticleLoss/Equality/Obstruction.lean) applies for N ≥ 5 and q ≥ 2. Neither needs a design-existence input. |

The general [complete-resolution hypothesis](ParticleLoss/Progression/Model.lean) is [Keevash, The existence of designs II, Theorem 1.3](https://arxiv.org/pdf/1802.05900v1#page=3). It provides no numerical threshold. It is the only outside mathematical result assumed in the main conclusions above.

The library proves the three- and four-particle constructions, including the design results cited in the paper. For four particles, [eleven finite embeddings](AUDIT_NOTES.md#design-inputs) start an induction that produces augmented resolutions. Doubling gives ordinary resolutions, including the additional residue 8 modulo 12. A separate pair handles q = 2. In each part of Theorem 6 a code with nonnegative coefficients attains the bound against arbitrary competing codes.

## Memory use

A separate one-thread build of [the search on thirteen points](ParticleLoss/Thirteen/Second.lean) reached 6,519 MiB of resident memory. The [Decade](ParticleLoss/Decade/Statements.lean) build batch reached 6,490,736 KiB. The largest resident set in the module replay was 7,879,956 KiB for Thirteen.Second. During the separate full-export checks, con-ron reached 9,676,988 KiB. These measurements cover individual processes. Peak memory on another system or with several compilation jobs can be higher.

## Checking the scope

The [proof steps](PROOF_STEPS.tsv) give results by passage. The [declaration map](CLAIM_MAP.tsv) also includes intermediate implications. For example, [Families.three_particles](ParticleLoss/Families/Consequences.lean#L33) takes two design inputs. The [Kirkman](ParticleLoss/KirkmanOrders/Statements.lean) and [Hanani](ParticleLoss/HananiComplete/Statements.lean) constructions supply them. To determine which hypotheses a theorem takes, read its type alongside the axiom report.

The [verification command](README.md#how-to-verify) checks the source list and the logical dependencies of every mapped declaration. After the build, `lake env lean PrintAxioms.lean` displays the headline types and their axiom lists. A hypothesis such as complete resolution existence appears in the type even when the list contains only standard logical axioms.

With Lean 4.35.0 and Mathlib v4.35.0, the library was built in batches from empty project output. The command completed the build, including both comparison modules. The 1,069 dependency reports used only the standard logical axioms. The ten headline statements and their axiom lists were also checked.

For the [two-mode classification](RegistryChallenge.lean), both `lake comparator --config=comparator.json` and its `--paranoid` mode passed. Standard mode used Lean’s default kernel. Paranoid mode checked the same exports with the paranoid Lean checker, lean4lean in import mode, bundled NanoDa 0.4.19, con-leche and con-ron in verified mode, and the default Lean kernel. All seven checker runs passed, counting the default kernel once in each mode. The solution export contained 21,026 declaration records. The comparison covers only the unrounded equality question.

## Full library replay

The [replay script](scripts/kernel_replay.sh) checks the compiled library and the solution module and tests a shared export. All 853 modules passed individual replay. The library export contained 74,668 declaration records including dependencies. It covered all 11,602 distinct requested names, including the 1,069 mapped declarations.

Lean’s default kernel accepted the full export. In import mode, lean4lean also accepted it and reported 74,665 declarations. This count treats the four quotient records as one. Bundled NanoDa 0.4.19 counted inductive types, constructors and recursors separately. It checked 77,266 declarations with no typechecker errors and reported one pretty-printer error, “Unable to print axioms”. The separate export analysis found exactly the three standard logical axioms.

Three full-export checks reached the script’s 2,400-second limit without a verdict on their first runs. They were `leanchecker-paranoid --from-export`, con-leche and con-ron. Both con checkers ran in verified mode and reported moving two declarations for natural-number multiplication ahead of the operations that depend on them. The first sequence therefore ended with three acceptances out of six. The earlier paranoid comparison used the smaller export for the two-mode theorem.

All six full-export checks accepted the same file after separate longer runs of the three unfinished checks. Lean’s paranoid checker accepted it in 2,771 seconds. In verified mode, con-leche accepted all 74,668 declarations in 3,015 seconds and con-ron accepted all 74,668 in 3,879 seconds. The file’s SHA-256 digest was unchanged. The supplied script retains its 2,400-second limit per invocation, so the full replay may require more time than the script allows.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
