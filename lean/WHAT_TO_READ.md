# What to Read: Guide to the Lean 4 Formalization (Paper 261-P, Version 1)

This guide explains the structure of the Lean 4 library `IsingAiryLowerBound` accompanying version 1 of *Sharp Airy asymptotics for the lightest particle mass in the ordered planar Ising scaling limit*.

## Library Comments Policy

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Directory Layout

- `IsingAiryLowerBound/External/` — Self-contained pure-Mathlib finite-volume Ising and lattice correlation foundation (5 modules):
  - `LatticeCorrelation.lean`: Ahlswede–Daykin four-functions theorem, Holley domination, FKG inequality.
  - `IsingModel.lean`: finite-volume ferromagnetic Ising Hamiltonian, Gibbs measure, spin-flip symmetry, pressure convexity.
  - `IsingCorrelation.lean`: Griffiths I, Griffiths II coupling/field monotonicity, Lebowitz 4-spin inequality.
  - `GriffithsHurstSherman.lean`: GHS third-cumulant inequality, concavity of magnetization, antitonicity of covariance along positive field lines.
  - `RandomCurrent.lean`: random-current expansion and switching lemma on finite graphs.
- `IsingAiryLowerBound/Defs/` — Core definitions, assumed-inequality structures, and consistency witness (3 modules):
  - `Airy.lean`: concrete entire power-series definition of `Ai(x)` and its first negative zero `-z₁`.
  - `Core.lean`: six explicit theorem-parameter structures (`NarrowStripBridge`, `DualDecayBridge`, `WallPinningBridge`, `ZigzagTubeBridge`, `DecompositionBridge`, `PublishedScalingInputs`) bundling assumed inequalities for arbitrary functions (`mGap`, `pDRC`, `pFK`, `pinRatioSq`, `covTube`, `sigma1`, `m`, `covCont`) together with provenance tags to cited papers.
  - `Witness.lean`: constructive consistency proof (`exists_publishedScalingInputs`) exhibiting a trivial model (`pDRC = pFK = 0`, `sigma1 = 0`, `pinRatioSq = 1`, `m(u) = μ + λ₁ u^{2/3}`) satisfying every field of all six structures simultaneously (proving non-contradiction, not that the Ising model satisfies them).
- `IsingAiryLowerBound/Proofs/` — 22 self-contained proof modules covering finite-dimensional, analytic, combinatorial, and finite-volume Ising steps across all six sections of the paper:
  - `ScaleHierarchy.lean`: exact `β_c, β_R, β*, κ, μ, M_0, κ_R, λ_1`, Kramers–Wannier identity `sinh(2β) sinh(2β*) = 1`, Table 1 vanishing margins, Markov wide-slab bound.
  - `AiryProperties.lean`: entireness of `Ai`, exact ODE `Ai''(x) = x Ai(x)`, general Picone identity `picone_nonneg`, `3/2 ≤ z₁ ≤ 39/10` (`z₁ < 4`), `Ai(-z₁) = 0`, strict positivity on `[0, z₁)`.
  - `AiryVariational.lean`: Dirichlet Airy Rayleigh–Ritz lower bound on `[0, L]` (`0 < L ≤ z₁`), Case 1 improper exponential-tail integral identity on `(L, ∞)` and strict `< α b²` bound, Case 2 1D integral IMS localization identity on `[a, b]`, exact McCoy–Wu rescaling `z₁/(κ a_u²) = λ₁ u^{2/3}`, center-of-mass/relative kinetic split.
  - `RobinLaplacian.lean`: `0 < ρ_N < ρ_0 = e^{-2β} coth β < 1`, phase derivative bounds, strict positive definiteness of `robinLaplacian`.
  - `FreeFermionSpectrum.lean`: Lagrange sine-squared sum, uniform sine-sequence bounds, absence of boundary zero modes (`a < γ`).
  - `RobinEigenmodes.lean`: exact discrete Robin Laplacian eigenvector equation `robinLaplacian_mulVec_sin`, continuous phase function `robinPhase` and exact derivative `hasDerivAt_robinPhase`, and `robin_quantization_and_eigenvector_bounds` proving quantization `Φ(k_m) = m π`, mode spacing, and exact unit-norm eigenvectors of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` obeying `L^∞` and first-difference bounds.
  - `ReflectionAlgebra.lean`: algebraic reflection decomposition `Kᵀ = -K`, `C = (1 - K) S̃ = S̃(1 + K)`, `C² = 1 + Kᵀ K`, commutator `[L_N, sgn_x]` as difference of two rank-one matrices, finite telescoping identities.
  - `TwoWallReflAndShells.lean`: exact two-wall reflection sum `-2 |j₂ - j₁|`, commutator `[S₁, S_x]` as difference of two rank-one matrices, summability and bounds for scalar dyadic sums and the exponential tail sum.
  - `SmoothIMS.lean`: finite-dimensional matrix IMS double-commutator identity, pointwise `η`-identity, scalar resolvent kernel bound.
  - `StripAndLowEnergy.lean`: scalar RSW magnetization inequality, calculus double-integral vacuum bound, scalar IMS unimodal headroom, Combes–Thomas ray integral and scalar contraction factor, narrow-strip gap assembly.
  - `PolarFactor.lean`: complex eigenvalue real-part positivity (`polar_eigval_re_pos`), Bogoliubov norm-difference identity, contraction transfer lemma.
  - `PolarFactorFull.lean`: full finite-dimensional polar-factor Bogoliubov contraction (`polar_factor_symm_pos_def` and `polar_factor_bogoliubov_contraction`) proving from `B = P * Q`, `Pᵀ = P`, `P > 0`, `Qᵀ * Q = 1`, `⟨x, B x⟩ > 0` that `½(Q + Qᵀ) > 0`, `U = (1/√2)(Q + 1)` is invertible, and `‖(V U⁻¹) z‖₂ < ‖z‖₂` for all `z ≠ 0`.
  - `BoundaryDualCorrelations.lean`: scalar half-plane fermion sum bound, boundary arm square-root bound, rectangle denominator/numerator and ground-state energy scalar bounds.
  - `ExteriorSquareGap.lean`: exterior-square determinant identity, weighted Schur test, scalar product inequality `tensor_product_zero_loss_gap`.
  - `GaugeCocycle.lean`: constructive `ℤ₂`-cocycle box gauge `boxGauge` on `Fin (M + 1) × Fin (N + 1)` eliminating frustration and preserving DRC equality on horizontal and vertical edges.
  - `FiniteVolumeGaugeAndGHS.lean`: finite-volume Ising Hamiltonian gauge invariance (`isingHamiltonian_boxGauge`), partition-function invariance (`isingPartition_boxGauge`), and spin-correlation gauge transformation (`isingExpect_boxGauge`) on rectangular boxes `Fin (M + 1) × Fin (N + 1)`.
  - `SliceAndSweep.lean`: even/odd binomial identity, FKG fourth-root trick, five-event FKG cancellation, pigeonhole congruence class, count of non-full grid rows.
  - `SmallPocketGHS.lean`: concrete finite-volume GHS pocket magnetization bound, exponential area bound for `g' ≤ -a`, exponential inequality conversion.
  - `SweepAndPinning.lean`: wall-pinning ratio identity, concrete finite-volume Griffiths/FKG all-plus monotonicity, multi-leg seam cancellation, sweep column sum bound.
  - `KlarnerAnimals.lean`: constructive spanning-tree closed-walk surjection proving Klarner's `(rootedEightAnimals M).card ≤ 64 ^ M` for 8-connected rooted lattice animals in `ℤ²`.
  - `DualAndFamilyAssembly.lean`: cross-ratio monotonicity, 7-step dual DRC and 5-step dual FK-Ising scalar reductions, padded tile-animal wall-pinning specialization, Subcase 1a/1b exponents, Family 1 + Family 2 assembly.
  - `ContinuumUpgrade.lean`: FKG association dominance, grid-to-continuous-time exponential decay upgrade, `liminf` lower bound and exact convergence to `λ₁`.
- `IsingAiryLowerBound/Paper/Statements.lean` — Public declarations for all 18 numbered items of version 1 of the paper (11 unconditional partial/finite-dimensional declarations and 7 conditional declarations over `Defs/Core.lean`).
- `RegistryChallenge.lean` & `RegistrySolution.lean` — Standalone Mathlib-only comparison interface (`comparator.json`) containing three unconditional theorems with zero custom axioms and zero input structures.
- `PrintAxioms.lean` — Axiom check confirming that every checked declaration uses only Lean's standard axioms.

## Cited Literature and Assumed-Inequality Structures (`Defs/Core.lean`)

The 7 conditional declarations (`theorem_1_1`, `theorem_2_1`, `proposition_3_1`, `proposition_4_2`, `theorem_5_3`, `remark_5_4`, `proposition_6_2`) quantify over arbitrary functions satisfying explicit structure fields in `IsingAiryLowerBound/Defs/Core.lean`:
1. **Cited published works referenced in field comments:** `CGN` (Camia–Garban–Newman 2015), `PartFour` (companion paper, Zenodo `doi:10.5281/zenodo.25604528`), `PartN` (companion paper, Zenodo `doi:10.5281/zenodo.25630120`), `WMTB` (Wu–McCoy–Tracy–Barouch 1976), `DCHN` (Duminil-Copin–Hongler–Nolin 2011), `DCGP` (Duminil-Copin–Garban–Pete 2014), `KST23` (Köhler-Schindler–Tassion 2023), `BalianBrezin` (1969), `NewmanGauss` (1975), `Aizenman82`/`ADCS` (switching lemma), `Lebowitz` (1974), `Edwards–Sokal`/`Kramers–Wannier`, and `Löwner–Heinz`.
2. **Assumed infinite-volume / scaling-limit inequalities in `Defs/Core.lean`:**
   - `NarrowStripBridge.ims_spectral_reduction`: assumes for the abstract function `mGap` that `mGap u W R = -R log(lam1 / lam0)` with `1 ≤ lam0`, `0 < lam1 ≤ 1 - (1 / R) * (μ + (λ₁ - δ) u^{2/3} - C_err * (u log(1/u) + u² W log(1/u)))` eventually as `R → ∞`.
   - `DualDecayBridge.drc_inputs` and `fk_inputs`: assume the finite-volume FKG/RSW/Lebowitz 4-point inequalities for abstract functions `pDRC`, `pFK` feeding the 7-step and 5-step scalar reductions.
   - `WallPinningBridge.pin_general`: assumes the general wall-pinning inequality for the abstract function `pinRatioSq` feeding the padded tile-animal specialization.
   - `ZigzagTubeBridge.tube_transfer`: assumes the strip-gap-to-tube-decay implication for the abstract function `covTube` on grid times `t = N T₀` (`T₀ = slabHeight u = u^{-7/6}`).
   - `DecompositionBridge.fam1_subcase_bound`: assumes the two-term exponential bound for the abstract function `sigma1` on grid times `t = N T₀`.
   - `PublishedScalingInputs.m_upper`, `covCont_anti`, `covCont_grid_decomp`, `massGap_ge_of_exp_decay`: assume the upper bound for `m(u)` (cited from `PartN`), monotone decay of `covCont`, the `R → ∞` cluster-expansion bound on grid times `t = N T₀` using `(rootedEightAnimals M).card` and `pinRatioSq`, and the step from exponential decay to the mass gap (which the paper proves itself).

## Verification Checks

- **Lean 4 kernel:** `lake build IsingAiryLowerBound RegistrySolution` and `lake env lean PrintAxioms.lean`.
- **Comparator:** compares the types of the three unconditional theorems declared in `RegistryChallenge.lean` against their proofs exported by `RegistrySolution.lean`.
- **nanoda:** independent Lean kernel checker run on the compiled environment.
