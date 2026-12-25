# Proof routes and hypotheses

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists Lean declarations, including helper results and alternative proofs. [PROOF_STEPS.tsv](PROOF_STEPS.tsv) records the strongest proof for each passage. A theorem with an existence hypothesis keeps that hypothesis in the declaration map even where another theorem proves the same conclusion unconditionally.

Both maps use line numbers from the [TeX source of v0.90](https://github.com/david44hello/paper_quantum-codes-particle-loss/blob/v0.90/paper/Goel_particle_loss_v0.90.tex). Its MD5 is `42906569c11629d80cb5d748d8ec1aea`. The matching PDF has MD5 `4ec62f4cd886aec4f26cb6ffac26425c`.

## Logical recovery and the physical channel

[Physical](ParticleLoss/Physical/Statements.lean) relates the recovery of logical matrix units to the recovery of supported input states. For a positive-dimensional code a logical recovery can be followed by re-encoding. Conversely the physical decoder can be followed by a trace-preserving extension of the inverse on the code. Bounds formulated for all encoders quantify over all natural-number logical dimensions (including zero); for nonempty survivor sectors, trace-preserving logical recovery requires positive logical dimension.

The weighted binary model assigns the same amplitude to all ordered strings with the same occupation. Multiplication by the square root of the binomial coefficient gives the coefficient in the normalized occupation basis. [DecoderChange](ParticleLoss/DecoderChange/Statements.lean) transports the recovery matrices in both directions. In the weighted pairing the first variable is linear, so the arguments are exchanged when expressing a bra-first matrix element.

## Two-mode proof

For equality at N = 2j ≥ 4, the centered projector yields a symmetric vector on 2N particles with uniform marginal on N−1 particles. [SpinProjector.normalized](ParticleLoss/SpinProjector/State.lean) gives its normalization and all lower marginals. [Printed.count](ParticleLoss/Printed/Count.lean) bounds j(j+1) independent images by 4j. At N = 8 this would require twenty vectors in dimension sixteen.

The separate proof used for the comparison in [TwoMode.perfect_iff](ParticleLoss/TwoMode/Statements.lean) uses the signed reversal recurrence and a one-creation count. With p = N−1, [TwoMode.windows_bound](ParticleLoss/TwoMode/Independent.lean) bounds 2p images by p+5. At N = 8 this would require fourteen vectors in dimension twelve. Both proofs exclude larger even counts. The odd case uses parity before rounding.

[SpinExamples](ParticleLoss/SpinExamples/Statements.lean) checks the four-particle coefficients against [Chuang, Leung and Yamamoto, Eq. (3.1)](https://arxiv.org/pdf/quant-ph/9610043#page=3). It identifies the last two six-particle vectors with [Okada’s general construction, section 2.4.2 at k = 6](https://arxiv.org/pdf/2502.14165#page=52), in reverse order. For magnetic label 3−i, the triple equals the third, first and negative second vectors in [Serrano-Ensástiga, Chryssomalakos and Martin, Eq. (D7)](https://arxiv.org/pdf/2404.15548#page=12). These comparisons concern finite coordinate formulas.

## Route differences

- The dimension bound has a direct finite sum-of-squares proof in [Bound](ParticleLoss/Bound/Statements.lean). The entropy argument includes the conditional-entropy dilation, concavity and averaging. Phase signs suffice for the finite average in the hard-core sector.
- The balance conclusion has a spectral proof in [Rigidity](ParticleLoss/Rigidity/Balance.lean) and an overlap proof in [Equality](ParticleLoss/Equality/Balance.lean). The latter also gives a support argument. Nonnegative loss columns and vanishing off-diagonal survivor entries force at most one nonzero coordinate in each column.
- [HigherModes](ParticleLoss/HigherModes/Statements.lean) rules out the two-mode unitary dual identification for three or more modes in positive degree. It leaves the attainment problem open.

## Design inputs

The general progression uses the [complete resolution theorem of Keevash](https://arxiv.org/pdf/1802.05900v1#page=3). The proof extracts just two levels. The hierarchy is an explicit hypothesis, with no bound on its onset.

For three particles the parameterized proofs use the refereed statements in [Beth et al., Lemma 20](https://www.iap.tu-darmstadt.de/media/iap_tqp/pdf_publikationen/publikation_alber/publikationen_pdf/2003/2003_A_New_Class_of_Designs_Which_Protect_against_quantum_jumps.pdf#page=13) and [Vanstone et al.](https://doi.org/10.1007/BF02784058). [KirkmanOrders.kirkman](ParticleLoss/KirkmanOrders/Statements.lean) supplies the full parallel classes. [HananiComplete.existence](ParticleLoss/HananiComplete/Statements.lean) supplies the almost parallel classes, including the prescribed sizes at order 49. These proofs remove both existence hypotheses from Theorem 6(i). Absence of a Hanani design at seven and thirteen leaves open the possibility of other encodings.

For four particles the paper invokes [Hartman](https://doi.org/10.1016/0097-3165(87)90028-8) and [Ji and Zhu](https://doi.org/10.1137/S0895480104440584) for ordinary resolutions, and [Meng, Ji and Du](https://doi.org/10.1016/j.disc.2010.03.015) for augmented resolutions. All three sources are refereed. The [corresponding statements](ParticleLoss/Families/Inputs.lean) are conclusions in [CompleteFour](ParticleLoss/CompleteFour/Proof.lean). Its proof uses the following constructions.

An augmented resolution partitions the points in each row into pairs and quadruples. Every pair occurs once as a cell and every triple lies in exactly one quadruple. The [induction](ParticleLoss/LargerParents/Proof.lean) first checks a finite list of growth and composition steps. It then reduces each larger eligible order to a smaller one, handling ten exceptional orders separately. This yields augmented resolutions at orders greater than two congruent to 2 or 10 modulo 12. [Doubling](ParticleLoss/FourDesigns/Residues.lean) supplies ordinary resolutions at orders congruent to 4 or 8 modulo 12. A single pair serves at order two.

The [first finite reduction](ParticleLoss/MatchedFifty/Results.lean) assumes a sixteen-point subsystem at order 38. The [alternative induction](ParticleLoss/LargerParents/Proof.lean) bypasses this hypothesis. Its [eleven embeddings](ParticleLoss/LargerParents/Model.lean) come from the following resolutions.

| Outer order | Embedded orders |
| --- | --- |
| [46](ParticleLoss/FortySixLinks/Results.lean) | 10, 14 and 16 |
| [50](ParticleLoss/MatchedFifty/Results.lean) | 14 and 16 |
| [58](ParticleLoss/FiftyEightLink/Embedding.lean) | 14 |
| 62 | [14](ParticleLoss/FirstSixtyTwo/Embedding.lean) and [16](ParticleLoss/NextSixtyTwo/Embedding.lean) |
| [70](ParticleLoss/SeventyLink/Embedding.lean) | 34 |
| [82](ParticleLoss/EightyTwoLink/Embedding.lean) | 22 |
| [94](ParticleLoss/NinetyFourLink/Embedding.lean) | 46 |

Each embedding may use its own outer resolution. [Replacement](ParticleLoss/Replacement/Proof.lean) allows composition even when the intermediate resolutions differ. At order 94, equality of all 375 rows on the first 46 points transfers the entire smaller resolution.

The [cell test](ParticleLoss/CellWord/Proof.lean) checks each color against its list of members. The [gap scan](ParticleLoss/OrderedRows/Proof.lean) checks the assigned row for each increasing pair and triple. [RowWitness](ParticleLoss/RowWitness/Proof.lean) proves uniqueness by counting. For an embedded resolution the point and row maps preserve every whole cell.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
