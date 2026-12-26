-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Defs.Airy
public import IsingAiryLowerBound.Defs.Core
public import IsingAiryLowerBound.Defs.Witness
public import IsingAiryLowerBound.Proofs.AiryPositivity
public import IsingAiryLowerBound.Proofs.StripMajorana
public import IsingAiryLowerBound.Proofs.StripFreeFermion
public import IsingAiryLowerBound.Proofs.StripReflection
public import IsingAiryLowerBound.Proofs.StripReflectionShells
public import IsingAiryLowerBound.Proofs.FoundationWiring
public import IsingAiryLowerBound.Paper.Statements

/-!
# McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit

Root module of the Lean 4 formalization of *McCoy and Wu's (1978) Leading Airy Law Holds for the
Lightest Particle in the Ordered Planar Ising Scaling Limit* (v1.00).
Exports all definitions, the non-vacuity witness, all proof and external foundation modules,
and all 18 numbered paper statements in `IsingAiryLowerBound.Paper`.
-/
