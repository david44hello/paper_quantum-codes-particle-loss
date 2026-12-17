# Perfect Quantum Codes Against Particle Loss from Nested Designs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quantum-codes-particle-loss).

The [comparison statement](RegistryChallenge.lean) asks exactly when a two-mode bosonic code correcting one particle loss has dimension half the particle count. For N ≥ 2, equality before rounding is attainable exactly at N = 2, 4 and 6. The recovery acts on the survivors without knowing the lost mode.

The companion library proves the dimension bounds, the decoder from a supplied nested design, the three- and four-particle families, and the balance and sign restrictions. The general exact progression, sharp asymptotic and attainment of the marginal bound use Keevash’s complete resolution theorem as an explicit hypothesis. See the [proof guide](WHAT_TO_READ.md) for the hypotheses, constructions and scope.

## How to verify

Allow more than 6.37 GiB of available memory for Lean and leave room for the operating system. The script requests one thread. See [memory use](WHAT_TO_READ.md#memory-use) for the measurements.

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and GNU coreutils. From this directory run

```sh
./scripts/check.sh
```

On success the last line reads `PASS Build, source scan and mapped declaration audit.`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
