# McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit

**Partial Lean 4 formalization.** Theorems 1.1, 2.1 and 5.3 remain unproved in Lean for the Ising model. The deductions for abstract functions assume steps of our own proof, including the strip reduction, the dual decay estimate with its exponential factor and the identification of the scaling limit with a shifted heat form.

Lean 4 and nanoda 0.4.32 checked the proofs. The lake comparator check covers two statements with their hypotheses. One gives the one-dimensional Airy variational bounds and McCoy–Wu rescaling. The other gives the finite-strip free-fermion spectrum, a reflection identity and a momentum-shell bound. The theorem numbers follow version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/tree/main/lean

The guide in the [`lean` folder](lean/README.md) explains the module layout, proved statements, input interfaces, and verification commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
