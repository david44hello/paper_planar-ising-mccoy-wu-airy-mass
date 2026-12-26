-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import IsingAiryLowerBound.Defs.Airy
public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.KlarnerAnimals

@[expose] public section

/-!
# Core Input Interfaces for Paper 261-P (v1.00)

Defines the input bundles connecting the unconditional finite-dimensional, analytic,
combinatorial, and finite-volume Ising proofs in `IsingAiryLowerBound/Proofs/` and
`IsingAiryLowerBound/External/` to the infinite-volume lattice and continuum scaling-limit
observables of Paper 261-P (*Sharp Airy asymptotics for the lightest particle mass in the
ordered planar Ising scaling limit*, v1.00).

Every field below is explicitly tagged as either:
- `[Literature: ...]` for a cited external result, or
- `[Interface bridge: ...]` for an infinite-volume / Fock-space / lattice-to-continuum
  interface connecting the finite-dimensional or finite-volume Lean proofs in `Proofs/`
  and `External/` to the infinite-volume observables.

Logical consistency and simultaneous satisfiability of all structures in this file are
proved constructively in `IsingAiryLowerBound/Defs/Witness.lean`.
-/

namespace IsingAiryLowerBound

open Filter Topology
open scoped Real

/-- Input interface for Theorem 2.1 (`str:main`, uniform narrow-strip Airy lower bound).
Connects the proved finite-dimensional free-fermion, Robin-Laplacian, reflection-algebra,
momentum-shell, IMS, Airy-variational, and Combes–Thomas modules in `Proofs/` to the
infinite-strip transfer-matrix mass gap `mGap u W R`. -/
structure NarrowStripBridge where
  /-- Narrow-strip mass gap `m_{W,R}^+(u)` at field `u`, scaled half-width `W`, and scale `R`. -/
  mGap : ℝ → ℝ → ℝ → ℝ
  /-- Universal constant controlling the `O(u log(1/u) + u² W log(1/u))` IMS/sector error. -/
  C_err : ℝ
  /-- Nonnegativity of the universal error constant. -/
  C_err_nonneg : 0 ≤ C_err
  /-- `[Literature: BalianBrezin, DCHN, WMTB, PartN, GHS, GriffithsII, Löwner-Heinz]` +
  `[Interface bridge: Lemmas 2.2–2.8 Fock-space transfer-matrix reduction]`:
  for every `δ > 0`, eventually for small `u`, narrow `W ∈ [u^{-9/8}/2, 2 u^{-5/4}]`,
  and large `R`, the normalized strip transfer-matrix spectral gap `mGap u W R = -R log(λ₁/λ₀)`
  satisfies the IMS/Airy spectral upper bound on `λ₁`. -/
  ims_spectral_reduction :
    ∀ δ > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∀ W, (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ W → W ≤ 2 * u ^ (-5 / 4 : ℝ) →
      ∀ᶠ R : ℝ in atTop,
        0 < R ∧
        ∃ lam0 lam1 : ℝ, 1 ≤ lam0 ∧ 0 < lam1 ∧
          mGap u W R = -R * Real.log (lam1 / lam0) ∧
          lam1 ≤ 1 - (1 / R) * (mu + (lambda1 - δ) * u ^ (2 / 3 : ℝ) -
            C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u)))

/-- Input interface for Theorem 5.3 (`dua:box`) and Remark 5.4 (`dua:fkrem`):
uniform box-to-box dual DRC and dual FK-Ising decay. -/
structure DualDecayBridge where
  /-- Box-to-box dual DRC connection probability between `R × R` squares at distance `r₀ R`. -/
  pDRC : ℝ → ℝ → ℝ
  /-- Box-to-box dual FK-Ising connection probability between `R × R` squares at distance `r₀ R`. -/
  pFK : ℝ → ℝ → ℝ
  /-- Minimal scale `R₀ ≥ 1`. -/
  R0 : ℝ
  hR0 : 1 ≤ R0
  /-- `[Literature: KST23]` uniform RSW long-crossing lower bound `p_long > 0`. -/
  p_long : ℝ
  hp_long : 0 < p_long
  /-- `[Literature: WMTB / PartN]` universal two-point lower constant `c₃ > 0`. -/
  c3 : ℝ
  hc3 : 0 < c3
  /-- `[Literature: Lebowitz, PartFour Thm 5.1]` universal four-point upper constant `C₂ ≥ 0`. -/
  C2 : ℝ
  hC2 : 0 ≤ C2
  /-- `[Interface bridge: Theorem 5.3 Steps 1–7]` finite-volume FKG, symmetry, and Lebowitz
  four-point inputs for `pDRC R r₀` at `R ≥ R0`, `r₀ ≥ 10`. -/
  drc_inputs : ∀ R r₀ : ℝ, R0 ≤ R → 10 ≤ r₀ →
    ∃ p_pp p_circ p_arm : ℝ,
      0 ≤ p_pp ∧
      pDRC R r₀ ≤ 4 * p_pp ∧
      p_long ^ 4 ≤ p_circ ∧
      0 ≤ p_arm ∧
      c3 * R ^ (-1 / 4 : ℝ) ≤ 4 * p_arm ^ 2 ∧
      p_circ ^ 2 * p_arm ^ 2 * p_pp ≤ C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(kappaR R * r₀))
  /-- `[Interface bridge: Remark 5.4 Steps 3–7]` Edwards–Sokal, FKG, and Lebowitz
  four-point inputs for `pFK R r₀` at `R ≥ R0`, `r₀ ≥ 10`. -/
  fk_inputs : ∀ R r₀ : ℝ, R0 ≤ R → 10 ≤ r₀ →
    ∃ p_circ p_arm : ℝ,
      0 ≤ pFK R r₀ ∧
      p_long ^ 4 ≤ p_circ ∧
      0 ≤ p_arm ∧
      c3 * R ^ (-1 / 4 : ℝ) ≤ 4 * p_arm ^ 2 ∧
      p_circ ^ 2 * p_arm ^ 2 * pFK R r₀ ≤ C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(kappaR R * r₀))

/-- Input interface for Proposition 3.1 (`pin:main`, uniform wall-pinning bound). -/
structure WallPinningBridge where
  /-- Squared partition-function ratio `((Z_{Λ\S}/Z_Λ)/(Z_{Λ'\S}/Z_{Λ'}))^2`
  parametrized by `(u, K, nW, lW, DW)`. -/
  pinRatioSq : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Universal constant `C ≥ 0` in the wall-pinning exponent. -/
  C_pin : ℝ
  hC_pin : 0 ≤ C_pin
  /-- Universal subcritical mixing rate `c > 0` (`PartFour` Lemma 5.4). -/
  c_pin : ℝ
  hc_pin : 0 < c_pin
  /-- `[Literature: FKG, GriffithsII, GHS, PartFour Lem 5.4, Edwards-Sokal]` +
  `[Interface bridge: Proposition 3.1 finite-volume pinning inequality]`:
  the general wall-pinning bound (3.1) for `u ∈ (0, 1)` and `DW ≥ 4`. -/
  pin_general : ∀ u K nW lW DW : ℝ,
    0 < u → u < 1 → 4 ≤ DW → 0 ≤ K → 0 ≤ nW → 0 ≤ lW →
    pinRatioSq u K nW lW DW ≤
      (16 : ℝ) ^ K * Real.exp (C_pin * lW * (Real.exp (-(c_pin * DW)) + u * DW) +
        C_pin * nW * (DW * Real.exp (-(c_pin * DW)) + u * DW ^ 2))

/-- Input interface for Proposition 4.2 (`tub:main`, zigzag-tube covariance decay),
parametrized by the narrow-strip model `strip : NarrowStripBridge`. -/
structure ZigzagTubeBridge (strip : NarrowStripBridge) where
  /-- Smeared covariance `Cov_{T_A, +, h}(X_R(f), X_R(τ_{(t,0)} f))` on a padded tile animal `A`
  of cardinality `M = |A|` at horizontal separation `t` and scale `R`. -/
  covTube : ℝ → ℝ → ℝ → ℕ → ℝ
  /-- Universal exponent error constant `C_tub ≥ 0` on the `u^{17/24} t` seam/wide-slab term. -/
  C_tub : ℝ
  hC_tub : 0 ≤ C_tub
  /-- `[Literature: DCGP Thm 1.3, BalianBrezin, FKG, GHS, NewmanGauss]` +
  `[Interface bridge: Proposition 4.2 exterior-square sweep & narrow-strip assembly]`:
  given any narrow-strip gap rate `γ` achieved uniformly on `W ∈ [u^{-9/8}/2, 2 u^{-5/4}]`
  at small `u`, the zigzag-tube covariance obeys the exponential decay bound (4.1)
  for every 8-connected tile animal of size `M < u^{13/12} t`. -/
  tube_transfer :
    ∀ (u γ : ℝ), 0 < u → u ≤ 1 →
      (∀ W, (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ W → W ≤ 2 * u ^ (-5 / 4 : ℝ) →
        ∀ᶠ R : ℝ in atTop, γ ≤ strip.mGap u W R) →
      ∃ Cu R0 : ℝ, 0 ≤ Cu ∧ 1 ≤ R0 ∧
        ∀ (N M : ℕ) (R : ℝ), 4 ≤ N →
          (M : ℝ) < animalThreshold u ((N : ℝ) * slabHeight u) →
          R0 ≤ R →
          covTube u R ((N : ℝ) * slabHeight u) M ≤
            Cu * Real.exp (-(γ * ((N : ℝ) * slabHeight u)) +
              C_tub * u ^ (17 / 24 : ℝ) * ((N : ℝ) * slabHeight u))

/-- Input interface for Proposition 6.2 (`dec:fam1`, exponential elimination of Family 1). -/
structure DecompositionBridge where
  /-- Family-1 contribution `Σ₁(Λ, R, t)` to the cluster decomposition at field `u`, scale `R`,
  and separation `t = N T₀`. -/
  sigma1 : ℝ → ℝ → ℝ → ℝ
  /-- Universal constant `C₁ ≥ 0` in `Σ₁ ≤ C₁ exp(-100 μ t)`. -/
  C_fam1 : ℝ
  hC_fam1 : 0 ≤ C_fam1
  /-- `[Literature: Aizenman82/ADCS, GHS, GriffithsII, WMTB, PartN]` +
  `[Interface bridge: Proposition 6.2 Subcase 1a/1b cluster sum]`:
  combining Klarner's 8-connected animal bound, the GHS small-pocket area bound (Lemma 6.1),
  and dual DRC box-to-box decay (Theorem 5.3) bounds `Σ₁` by the Subcase-1a and Subcase-1b
  exponential sums. -/
  fam1_subcase_bound :
    ∃ u₀ > 0, ∃ c₂ > 0,
      ∀ u, 0 < u → u ≤ u₀ →
      ∃ N₁ : ℕ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ (N : ℕ) (R : ℝ), N₁ ≤ N → R₀ ≤ R →
          let t := (N : ℝ) * slabHeight u
          let r1 := dualBoxScale u
          sigma1 u R t ≤
            (C_fam1 / 2) * Real.exp (-(M0 / 2000 * u ^ (-(5 / 24 : ℝ)) * t)) +
            (C_fam1 / 2) * Real.exp (-((c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ)) * t))

/-- Complete published + interface input bundle for Theorem 1.1 (`thm:P1`, Sharp McCoy–Wu Airy
asymptotics for the lightest particle mass `m(u)` in the ordered planar Ising scaling limit). -/
structure PublishedScalingInputs where
  strip : NarrowStripBridge
  dual : DualDecayBridge
  pin : WallPinningBridge
  tube : ZigzagTubeBridge strip
  decomp : DecompositionBridge
  /-- `[Literature: CGN, PartFour Thm 8.1]` Continuum lightest particle mass `m(u)` for `u > 0`. -/
  m : ℝ → ℝ
  /-- `[Literature: PartN Thm 1.1]` Matching upper bound
  `limsup_{u → 0+} (m(u) - μ) / u^{2/3} ≤ λ₁`. -/
  m_upper : ∀ ε > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), (m u - mu) / u ^ (2 / 3 : ℝ) ≤ lambda1 + ε
  /-- `[Literature: CGN, PartFour Thm 8.1]` Continuum smeared two-point covariance `φ_u(t)`
  at horizontal time separation `t ≥ 0`. -/
  covCont : ℝ → ℝ → ℝ
  /-- `[Literature: FKG, PartFour]` Monotone decay of `t ↦ covCont u t` on `[0, ∞)`
  (via FKG association dominance and reflection positivity). -/
  covCont_anti : ∀ u > 0, AntitoneOn (covCont u) (Set.Ici 0)
  /-- Nonnegativity of `covCont u 0`. -/
  covCont_0_nonneg : ∀ u > 0, 0 ≤ covCont u 0
  /-- `[Literature: CGN, PartFour Thm 8.1, Aizenman82/ADCS]` +
  `[Interface bridge: Section 6.2 lattice-to-continuum cluster assembly]`:
  at grid separations `t = N T₀`, the continuum covariance is bounded by the `R → ∞`
  limit of the Family-2 animal sum (weighted by `64^M` from Klarner's bound and the
  wall-pinning factor `pinRatioSq`) plus the Family-1 sum `sigma1`. -/
  covCont_grid_decomp :
    ∀ u, 0 < u → u ≤ 1 → ∀ (N : ℕ), 4 ≤ N →
      let t := (N : ℝ) * slabHeight u
      let DW := wallPadding pin.c_pin u
      ∀ (B_tube B_fam1 : ℝ),
        (∀ᶠ R : ℝ in atTop,
          (∀ M : ℕ, (M : ℝ) < animalThreshold u t → tube.covTube u R t M ≤ B_tube) ∧
          decomp.sigma1 u R t ≤ B_fam1) →
        covCont u t ≤
          (∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) *
              pin.pinRatioSq u (4 * (M : ℝ)) (8 * (M : ℝ))
                (3 * (M : ℝ) * (slabHeight u + tileWidth u)) DW) * B_tube +
          B_fam1
  /-- `[Literature: PartFour Thm 1.1 & Thm 8.1, CGN]` Osterwalder–Schrader spectral-gap
  extraction: exponential decay `covCont u t ≤ C' e^{-ν t}` for all `t ≥ 0` implies `ν ≤ m(u)`. -/
  massGap_ge_of_exp_decay :
    ∀ u > 0, ∀ ν : ℝ, 0 ≤ ν →
      (∃ C' ≥ 0, ∀ t ≥ 0, covCont u t ≤ C' * Real.exp (-ν * t)) →
      ν ≤ m u

end IsingAiryLowerBound
