<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization. Theorems 1.1, 2.1 and 5.3 remain unproved in Lean for the Ising model.** Comparator checks two results, the Airy variational bounds with rescaling and the finite-strip free-fermion spectrum with reflection estimates. Of the 18 numbered library declarations, 11 use no input structure from `Defs/Core.lean` and 7 do. Both groups include deductions that assume steps of our own proof. The mass asymptotic assumes, among other inputs, finite spectral measures with nonnegative energies almost everywhere for positive field, scaling convergence and our identification of the limit with the shifted heat form.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs compile under Lean's kernel | passed |
| nanoda | an independent proof checker verified the compiled environment | passed |
| Comparator | the two statements in `RegistryChallenge.lean` agree with the proofs in `IsingAiryLowerBound/Paper/Registry.lean` exported by `RegistrySolution.lean`. The 18 numbered library declarations are outside this comparison. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planar-ising-mccoy-wu-airy-mass/
<!-- LIVE-LINKS-END -->

# McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit: Lean 4 Proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass).

Theorem numbers as in version 1 of the paper.

## Scope and Assumptions

The Lean 4 library (`v4.37.1`) declares no custom or cited axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the numbered results to [Statements.lean](IsingAiryLowerBound/Paper/Statements.lean). A declaration may cover only part of a printed result.

The GHS and Griffiths results below use ferromagnetic couplings and nonnegative fields. Finite systems take `β ≥ 0`. Infinite systems use symmetric, nonnegative, row-summable couplings and free or plus states. The susceptibility estimates use a uniform nonnegative field increment, from zero in finite volume and in the plus state with summable covariance in infinite volume.

### Eleven declarations without the input structures from Core.lean

These still have hypotheses, including intermediate estimates from our proof.

  - `Lemma 2.2` (`lemma_2_2`): the spectrum, momenta, and eigenbasis of finite-`N` Lemma 2.2(i)–(ii) (omitting the explicit sine formula `w_m(j) = c_m sin(k_m j + θ₀(k_m))`, the operators `b_m, b_m†`, `H₀ = R ∑ γ_m b_m† b_m`, and continuum limit Lemma 2.2(iii)) — for `β > β_c`, exact Robin boundary parameters `0 < ρ_N < ρ_0 = e^{-2β} coth β < 1` and `c C - 1 = cosh(2(β - β*))`; strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0` and `rN ≥ 0`; physical specialization (`β = β_c + 1/R`, `W ≥ 1`, `R ≥ 6`, `|N - 2 W R| ≤ 1`) proving exact printed mode spacing `k_{m+1} - k_m ≥ π / (3 W R)` and a complete orthonormal eigenbasis `{w_m}` of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalues `2 sin²(k_m / 2)` and with `L^∞` and first-difference bounds; and for every `N ≥ 1` and `β > β_c`, a complete orthonormal even-parity eigenbasis `{ψ_S}` (`|S|` even) of the concrete `2^N × 2^N` `(+,+)` strip transfer matrix `stripTransfer0 N β` with eigenvalues `Λ₀ exp(-∑_{m ∈ S} γ_m)`, where the two-particle energy `γ_0 + γ_1` is strictly larger than `4(β - β*)`.
  - **Lemma 2.3** (`lemma_2_3`). The scalar magnetization bound uses `c m_d² ≤ C d^(−1/4)` with `c,d > 0` and `C,m_d ≥ 0`. The vacuum bound uses `v ≥ 0`, `f(0) = 0`, `f′(0) ≤ C₁`, both derivatives throughout `[0,v]` and `f″ ≤ A` there. Lean proves the GHS pocket and susceptibility estimates, covariance antitonicity, plus-box domination and the nonpositive third cumulant under the conditions above. The full printed finite-box estimates are omitted.
  - `Lemma 2.4` (`lemma_2_4`): finite-dimensional/scalar steps of Lemma 2.4 (printed Fock-space resolvent bound `(str:red)` omitted) — matrix IMS double-commutator identity (`X² + Y² = 1`), pointwise `η`-identity for `χ₁² + χ₂² = 1`, scalar unimodal headroom assuming `R ≥ 200 μ`, `E ≥ 1.2 μ`, and `0 < c ≤ 1 + 0.02 μ / R` (where `c` stands for the paper's `c₂₀^{1/20}`), scalar resolvent kernel inequality for `t > 0`, and `a ≤ -R log(1 - a / R)` for `0 < R` and `a < R`.
  - **Lemma 2.5** (`lemma_2_5`). For symmetric anticommuting matrices `A, B`, a two-sided inverse `C` of `A`, and `A + B = S̃` with `S̃² = 1`, Lean derives the reflection identities. It also proves finite-strip Majorana conjugation and commutator identities. For `1 ≤ x ≤ N`, `[kaufmanM2, matSx2]` is a scalar multiple of a difference of two outer products. The scalar can vanish.
    - The bound `(str:Sshell)` has constant 270 for `1 ≤ x ≤ N`, `W ≥ 1`, `R > 0`. It assumes orthonormal eigenvectors of `robinLaplacian N r0 rN` with eigenvalues `2 sin²(k_m/2)`, momenta in `(0, π)` spaced at least `π/(3 W R)` apart, `|w_m(j)| ≤ 2/√(W R)` and `|w_m(j) − w_m(j−1)| ≤ 2 k_m/√(W R)`. Lemma 2.2 supplies these hypotheses at its physical specialization.
    - The further bounds `(str:Cshell)`, `(str:BClow)` and the estimate for `B₁^{n/2} C H₁^{-1/4}` require the same hypotheses, `R ≥ 16`, `n ≥ 1`, the identity `C = (1 − K) S̃` and the Hilbert–Schmidt bound `(str:Khs)` with `C_K ≥ 0` for every integer `m ≥ 1`. The determinant identity and `(str:bb4)` are omitted. See `Proofs/StripReflection.lean` for the reflection matrix elements, Parseval and telescoping identities and `(str:bb2)` with the supplied two-sided inverse and vacuum.
  - `Lemma 2.6` (`lemma_2_6`): proof steps (printed bounds `(str:Kschur)`–`(str:Vpos)` omitted) — exact two-wall reflection sum `∑_{x=1}^N (sgn_x(j_1) sgn_x(j_2) - 1) = -2 |j_2 - j_1|` for `0 ≤ j_1, j_2 ≤ N` from the proof of Lemma 2.6(iii), plus scalar dyadic (`≤ 20 x^{1/8}` for `x ≥ 1`) and exponential tail (`≤ 1/x` for `x > 0`) sums.
  - `Lemma 2.7` (`lemma_2_7`): 1D Robin-slice Airy variational lower bound (for real `C¹` functions rather than `H¹`) and McCoy–Wu rescaling from the proof of Lemma 2.7(i) (the Fock-space operator inequality `⟨u₁, (H₀ - u V_bulk) u₁⟩ ≥ μ + (λ₁ - o_u(1)) u^{2/3}` of Lemma 2.7(i) and parts (ii)–(iii) are omitted) — convergence of the Airy power series for every real argument, `Ai''(x) = x Ai(x)`, `3/2 ≤ z_1 ≤ 39/10` (`z_1 < 4`), global positivity `Ai(x) > 0` on `(-z_1, ∞)` and `Ai'(x) < 0` on `(0, ∞)`, unconditional Dirichlet Picone bound on all `[0, L]` (`L > 0`, `C¹`, `φ(0) = φ(L) = 0`), McCoy–Wu rescaling `z₁ / (κ a_u²) = λ₁ u^{2/3}` for `u > 0` with `a_u = (2 M₀ κ u)^{-1/3}`, and Robin-slice Airy lower bounds with boundary term `α φ(L)²` (Case 1 for `α ≥ 4` and `0 < L ≤ α²/2` with no loss, and Case 2 for `α ≥ 4` and all `L > 0` with `z₁` replaced by `z₁ - (3π)² α⁻⁴`, both for real `C¹` functions with `φ(0) = 0`).
  - `Lemma 2.8` (`lemma_2_8`): two scalar inequalities from the proof of Lemma 2.8 (operator bound `(str:p4bd)` omitted) — Hankel ray integral `≤ 4/t` for `t, a > 0`, and scalar block contraction factor `δ^{-3/4} e^{-c₀ κ_R ℓ} ≤ 2^{3/4} u^{465/16}` for `c₀, κ > 0`, `0 < u ≤ 1`, the assumed estimates `κ_R ≥ (3/4) κ` and `δ ≥ (1/2) u^{5/4}`, and `ℓ = (40 / (c₀ κ)) log(1 / u)`.
  - **Lemma 4.1** (`lemma_4_1`). Given `B = P Q`, `Pᵀ = P`, `Qᵀ Q = 1` and strictly positive quadratic forms for `P` and `B` on nonzero vectors, set `U = (Q + 1)/√2` and `V = (Q − 1)/√2`. Lean proves that `U` is invertible and `‖(V U⁻¹) z‖₂ < ‖z‖₂` for every nonzero `z`. Positivity for the strip matrix `B` and the printed boundary correlations and probabilities remain open in Lean.
    - The other three conclusions are scalar consequences of **four estimates assumed from our proof**. For `R > 0` and integer `H ≥ 1`, the sum bound assumes (1) `c_m² ≤ 8/H` and (2) `γ_m ≥ (m+1)/(2H)` for `0 ≤ m ≤ H`. The square-root bound assumes (3) `c_RSW p² ≤ C₀/R`, with `c_RSW > 0`, `C₀, p ≥ 0` and `R > 0`. The energy bound assumes (4) `cosh γ₁ < cosh(κ_R/R) + π²/(2H²)` with `γ₁ ≥ 0` and `κ_R, R, H > 0`.
  - `Lemma 5.1` (`lemma_5_1`): finite-volume gauge step of Lemma 5.1(ii) including arbitrary outside-spin boundary conditioning field `h` on `Fin (M + 1) × Fin (N + 1)` (`BoxCocycle` supplies edge signs and assumes plaquette flatness. Lemma 5.1(i) and ratio-mixing `(dua:decouple)` omitted) — constructive `±1`-valued `boxGauge`, horizontal and vertical DRC equality preservation, exact partition-function invariance for `h = 0`, and for every `β, w, h` equality of the partition function with the unfrustrated model in the gauge-transformed field `τ · h`, arbitrary-observable expectation pushforward intertwining frustrated and unfrustrated interior DRC edge-agreement indicators identically, and transformation of each spin correlation on `A` by the factor `∏_{p ∈ A} τ_p`.
  - **Remark 5.2** (`remark_5_2`). Lean proves monotonicity of `(1+x)/(1−x)` for `x < 1`, Griffiths II monotonicity for ordered couplings and fields under the conditions above, and `sinh(2β) sinh(2β*) = 1` for `β > 0`. The cross-ratio inequality and model duality are omitted.
  - **Lemma 6.1** (`lemma_6_1`). Lean proves the GHS susceptibility estimates above, a scaling inequality and `exp(2g(h)) ≤ exp(−2ah)` given `h ≥ 0`, `g(0) = 0` and differentiability with `g′ ≤ −a` throughout `[0,h]`. The printed bound `(dec:ghsbd)` is omitted.

### Seven conditional declarations using parameters from [Core.lean](IsingAiryLowerBound/Defs/Core.lean)

The functions below are abstract. Applying the results to the Ising model still requires identifying the functions and proving that they satisfy the hypotheses together. The [reading guide](WHAT_TO_READ.md) gives the parameter ranges and sources.

- **Theorem 1.1** derives the lower bound and the limit for `(m(u) − μ)/u^{2/3}` from `PublishedScalingInputs`. These include the structures below and the companion paper's upper bound `m_upper`. The shifted grid covariance is defined as `heat (ρ u) (max (t − 1) 0)`. Its nonnegativity follows from the heat integral. Its monotonicity uses finiteness and almost-everywhere nonnegative energies for `u > 0`. Passing to the continuum uses both `gapLimit` (scaling convergence **and** our shifted-heat identification) and `gapGrid` (our finite-scale cluster bound). Extracting a mass bound from exponential decay uses `gapDense`, including totality, covariance limits, heat domination and the spectral-cut hypotheses.
- **Theorem 2.1** proves positivity, the eigenvalue formula and row-covariance decay for the physical strip mass when `R > 0` and the cross-couplings are nonnegative with at least one positive. A separate deduction for `mGap` assumes our spectral reduction `ims_spectral_reduction`. Lean does not identify the two masses or give the Airy bound for each allowed integer strip width.
- **Proposition 3.1** proves Griffiths monotonicity under the conditions above. It assumes `pin_general`, the general pinning bound for a function `pinRatioSq` of five real arguments, and derives its padded specialization. The walls, their disjointness and distances are absent.
- **Proposition 4.2** proves a scalar product inequality and deduces decay for `covTube` from the strip bound and our assumed `tube_transfer`.
- **Theorem 5.3 and Remark 5.4** bound `pDRC` and `pFK` for `R ≥ R₀ ≥ 1` and `r₀ ≥ 10`. The inputs `drc_inputs` and `fk_inputs` already contain the rate `exp(−κ_R r₀)` in product bounds. The Ising events and the annulus estimates are absent.
- **Proposition 6.2** proves the counting bound `64^M` and derives decay for `sigma1` given our two-term estimate `fam1_subcase_bound`.

[Witness.lean](IsingAiryLowerBound/Defs/Witness.lean) constructs an example satisfying all six structures simultaneously with a Dirac spectral measure. This establishes consistency only.

The two compared declarations are `airy_first_zero_and_mccoy_wu_rescaling` and `free_fermion_reflection_and_robin_spectrum`. Both are unconditional in the sense that they take no input structures or custom axioms. Their ordinary hypotheses, including those for the momentum-shell bound, appear in [RegistryChallenge.lean](RegistryChallenge.lean). See [formalization.yaml](formalization.yaml) for the comparison scope.

[WHAT_TO_READ.md](WHAT_TO_READ.md) documents the module layout, definitions, input structures, and verification checks in detail.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
lake build IsingAiryLowerBound RegistrySolution
lake env lean PrintAxioms.lean
```

Expected final lines of `lake env lean PrintAxioms.lean`: each checked theorem reports only Lean's standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [../LICENSE](../LICENSE).
