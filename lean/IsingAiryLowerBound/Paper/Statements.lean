-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Defs.Core
public import IsingAiryLowerBound.Proofs.AiryPositivity
public import IsingAiryLowerBound.Proofs.AiryProperties
public import IsingAiryLowerBound.Proofs.AiryVariational
public import IsingAiryLowerBound.Proofs.BoundaryDualCorrelations
public import IsingAiryLowerBound.Proofs.ContinuumUpgrade
public import IsingAiryLowerBound.Proofs.DualAndFamilyAssembly
public import IsingAiryLowerBound.Proofs.ExteriorSquareGap
public import IsingAiryLowerBound.Proofs.FiniteVolumeGaugeAndGHS
public import IsingAiryLowerBound.Proofs.FreeFermionSpectrum
public import IsingAiryLowerBound.Proofs.GaugeCocycle
public import IsingAiryLowerBound.Proofs.KlarnerAnimals
public import IsingAiryLowerBound.Proofs.PolarFactor
public import IsingAiryLowerBound.Proofs.PolarFactorFull
public import IsingAiryLowerBound.Proofs.ReflectionAlgebra
public import IsingAiryLowerBound.Proofs.RobinEigenmodes
public import IsingAiryLowerBound.Proofs.RobinLaplacian
public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.SliceAndSweep
public import IsingAiryLowerBound.Proofs.SmallPocketGHS
public import IsingAiryLowerBound.Proofs.SmoothIMS
public import IsingAiryLowerBound.Proofs.StripAndLowEnergy
public import IsingAiryLowerBound.Proofs.StripFreeFermion
public import IsingAiryLowerBound.Proofs.StripMajorana
public import IsingAiryLowerBound.Proofs.StripReflection
public import IsingAiryLowerBound.Proofs.StripReflectionShells
public import IsingAiryLowerBound.Proofs.SweepAndPinning
public import IsingAiryLowerBound.Proofs.TwoWallReflAndShells
public import IsingAiryLowerBound.Proofs.FoundationWiring

@[expose] public section

/-!
# Paper Statements (v1.00)

*McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit*

One-to-one public declaration interface covering all 18 numbered results of v1.00 of the paper:
- **Theorem 1.1 (`thm:P1`)**: Sharp McCoy–Wu Airy lower bound and exact asymptotic for `m(u)`
- **Theorem 2.1 (`str:main`)**: Uniform narrow-strip Airy lower bound
- **Lemma 2.2 (`str:ff`)**: Unconditional free-fermion `(+,+)` strip transfer-matrix diagonalization, Robin Laplacian, exact `π/(3WR)` spacing & orthonormal eigenbasis
- **Lemma 2.3 (`str:ghs`)**: Unconditional finite-box RSW magnetization, vacuum double-integral & GHS core
- **Lemma 2.4 (`str:ims`)**: Unconditional 2-piece matrix IMS identity (`X² + Y² = 1`), headroom & scalar inequalities
- **Lemma 2.5 (`str:bb`)**: Algebraic reflection decomposition, concrete Majorana conjugation `σ_0^z σ_x^z`, rank-2 `[kaufmanM2, matSx2]` (`str:Mcomm`), `[L_N, sgn_x]`, `[S_1, S_x]`, unconditional momentum-shell bound `(str:Sshell)`, and `(str:Cshell)`/`(str:BClow)` from `(str:Khs)` (infinite telescoping `str:Btel`, Parseval `str:parseval`, `reflA/B/Stilde`, and `H₂` action `str:bb2` proved in `Proofs/StripReflection.lean`)
- **Lemma 2.6 (`str:pos`)**: Unconditional two-wall reflection sum `-2|j₂ - j₁|` & scalar tail sums
- **Lemma 2.7 (`str:qultra`)**: 1D Robin-slice Airy variational lower bound (Case 1 & Case 2, for real `C¹` functions) and McCoy–Wu rescaling from the proof of Lemma 2.7(i) (Fock-space operator inequality and parts (ii)–(iii) omitted)
- **Lemma 2.8 (`str:p4`)**: Unconditional scalar ray integral & contraction factor (at `ℓ = (40/(c₀ κ)) log(1/u)`)
- **Proposition 3.1 (`pin:main`)**: Padded tile-animal wall-pinning bound (`D_W = (2/c) log(1/u)`) from `WallPinningBridge`
- **Lemma 4.1 (`tub:stripbdry`)**: Unconditional polar-factor contraction & scalar fermion bounds
- **Proposition 4.2 (`tub:main`)**: Zigzag-tube covariance decay at grid heights `t = N u^{-7/6}` (`N ≥ 4`) & scalar product bound
- **Lemma 5.1 (`dua:gauge`)**: Unconditional constructive `ℤ₂`-cocycle box gauge elimination
- **Remark 5.2 (`dua:mixrem`)**: Unconditional cross-ratio monotonicity, Griffiths II & Kramers–Wannier duality
- **Theorem 5.3 (`dua:box`)**: Uniform box-to-box dual DRC decay
- **Remark 5.4 (`dua:fkrem`)**: Uniform box-to-box subcritical dual FK-Ising decay
- **Lemma 6.1 (`dec:ghs`)**: Unconditional finite-volume GHS small-pocket magnetization & area-bound core
- **Proposition 6.2 (`dec:fam1`)**: Exponential elimination of Family 1

Short descriptions appear above each declaration; the complete hypotheses are the Lean statements themselves.
-/

namespace IsingAiryLowerBound.Paper

open Filter LatticeGibbs MeasureTheory PartTwoCore ProbabilityTheory Topology TransferGap
open scoped Real Matrix

/-! ## Section 2: Uniform Narrow-Strip Airy Lower Bound -/

/-- **Theorem 2.1 (`str:main`, Uniform narrow-strip Airy lower bound & interacting Ising strip
physical mass).**
1. Unconditional interacting strip transfer-operator theorem (`External/FoundationA/StripMass.lean`):
   for any finite interacting ferromagnetic Ising strip transfer operator `t = Strip.isingRow K g J hJ`,
   `t.mass R > 0`, `t.mass R = -R log(λ₁ / λ₀)` for the exact second-largest eigenvalue `λ₁`, and
   every row covariance decays as `|t.rowCov f g' n| ≤ ‖t.embed f‖ ‖t.embed g'‖ exp(-t.mass R · n/R)`.
2. Under `inp : NarrowStripBridge`, for every `ε > 0` there exists `u₀ > 0` such that for all
   `u ∈ (0, u₀]` and all `W ∈ [u^{-9/8}/2, 2 u^{-5/4}]`, eventually as `R → ∞`,
   `m_{W,R}^+(u) ≥ μ + (λ₁ - ε) u^{2/3}`. -/
theorem theorem_2_1 (inp : NarrowStripBridge) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (K : I → I → ℝ) (g J : I → ℝ)
      (hJ : ∀ i, 0 ≤ J i) (i : I), 0 < J i → ∀ R : ℝ, 0 < R →
      let t := Strip.isingRow K g J hJ
      0 < t.mass R ∧
      (∃ j : Strip.CenteredIndex (I → Bool),
        t.mass R = -R * Real.log (t.eigenvalue j.val / t.eigenvalue topEigIdx) ∧
        ∀ k : Strip.CenteredIndex (I → Bool), t.eigenvalue k.val ≤ t.eigenvalue j.val) ∧
      (∀ (f g' : (I → Bool) → ℝ) (n : ℕ),
        |t.rowCov f g' n| ≤ ‖t.embed f‖ * ‖t.embed g'‖ * Real.exp (-t.mass R * (n / R)))) ∧
    (∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∀ W, (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ W → W ≤ 2 * u ^ (-5 / 4 : ℝ) →
      ∀ᶠ R : ℝ in atTop,
        mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ) ≤ inp.mGap u W R) :=
  ⟨fun _ _ _ K g J hJ _ hi _ hR => Proofs.strip_isingRow_physical_mass K g J hJ hi hR,
   Proofs.narrow_strip_gap_assembly inp.C_err_nonneg inp.ims_spectral_reduction⟩

/-- **Lemma 2.2 (`str:ff`, Free-fermion `(+,+)` strip transfer-matrix diagonalization,
Robin Laplacian, exact `π/(3WR)` quantization, and orthonormal eigenfunctions).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Establishes:
1. Exact Robin boundary parameters `0 < ρ_N < ρ_0 = e^{-2β} coth β < 1` for `β > β_c`,
   `c C - 1 = cosh(2(β - β*))`, and phase derivative bounds `0 < θ'(k) ≤ 1/(1 - ρ)`.
2. Strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0, rN ≥ 0`.
3. Physical specialization (`β = β_c + 1/R`, `W ≥ 1`, `R ≥ 6`, `|N - 2 W R| ≤ 1`): exact Robin
   quantization `Φ(k_m) = m π`, exact printed mode spacing `k_{m+1} - k_m ≥ π/(3 W R)`, complete
   orthonormal eigenbasis `{w_m}` of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalues
   `2 sin²(k_m / 2)`, `|w_m(j)| ≤ 2/√(W R)`, and `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`.
4. Exact finite-`N` (`N ≥ 1`, `β > β_c`) free-fermion Fock-space diagonalization of the concrete
   `2^N × 2^N` `(+,+)` strip transfer matrix `stripTransfer0 N β` on `(Fin N → Bool) → ℂ`:
   strictly increasing `0 < k_0 < ... < k_N < π` and `2(β - β^*) < γ_0 < ... < γ_N` with
   `cosh γ_m = cosh(2(β - β^*)) + 2 sin²(k_m/2)`, `Λ₀ > 0`, complete orthonormal even-parity
   eigenbasis `{ψ_S : S ⊆ Fin (N + 1), Even |S|}` with eigenvalues `Λ₀ exp(-∑_{m ∈ S} γ_m)`,
   and exact two-particle spectral gap `γ_0 + γ_1 > 4(β - β^*)`. -/
theorem lemma_2_2 :
    (∀ β : ℝ, betaC < β →
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      c * C - 1 = Real.cosh (2 * (β - betaStar β)) ∧
      ρ0 = Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β) ∧
      0 < ρN ∧ ρN < ρ0 ∧ ρ0 < 1) ∧
    (∀ ρ k : ℝ, 0 < ρ → ρ < 1 →
      0 < (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) ∧
      (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) ≤ 1 / (1 - ρ)) ∧
    (∀ (N : ℕ) (r0 rN : ℝ) (v : Fin (N + 1) → ℝ), 0 < r0 → 0 ≤ rN → v ≠ 0 →
      0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        v i * Proofs.robinLaplacian N r0 rN i j * v j) ∧
    (∀ (N : ℕ) (W R : ℝ), 1 ≤ W → 6 ≤ R → |(N : ℝ) - 2 * W * R| ≤ 1 →
      let β := betaR R
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + Proofs.robinPhase ρ0 k + Proofs.robinPhase ρN k
      ∃ (k : ℕ → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
        (∀ m, 1 ≤ m → m ≤ N + 1 →
          0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi ∧
          (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m ∧
          k m ≤ Real.pi - Real.pi / (2 * (N : ℝ))) ∧
        (∀ m, 1 ≤ m → m ≤ N → Real.pi / (3 * W * R) ≤ k (m + 1) - k m) ∧
        (∀ m : Fin (N + 1),
          (Proofs.robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
            (2 * Real.sin (k (m.val + 1) / 2) ^ 2) • w m) ∧
        (∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0) ∧
        (∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m) ∧
        (∀ (m j : Fin (N + 1)), |w m j| ≤ 2 / Real.sqrt (W * R)) ∧
        (∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
          |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
            2 * k (m.val + 1) / Real.sqrt (W * R))) ∧
    (∀ (N : ℕ) (β : ℝ) (hN : 1 ≤ N), betaC < β →
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + Proofs.robinPhase ρ0 k + Proofs.robinPhase ρN k
      ∃ (k γ : Fin (N + 1) → ℝ) (Λ₀ : ℝ)
        (ψ : {S : Finset (Fin (N + 1)) // Even S.card} → (Fin N → Bool) → ℂ),
        (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi ∧ Φ (k m) = ((m.val + 1 : ℕ) : ℝ) * Real.pi) ∧
        StrictMono k ∧
        StrictMono γ ∧
        (∀ m : Fin (N + 1),
          2 * (β - betaStar β) < γ m ∧
          Real.cosh (γ m) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2) ∧
        0 < Λ₀ ∧
        (∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
          (Proofs.stripTransfer0 N β).mulVec (ψ S) =
            ((Λ₀ * Real.exp (-(∑ m ∈ S.val, γ m)) : ℝ) : ℂ) • ψ S) ∧
        (∀ S₁ S₂ : {S : Finset (Fin (N + 1)) // Even S.card},
          (∑ η : Fin N → Bool, star (ψ S₁ η) * ψ S₂ η) = if S₁ = S₂ then 1 else 0) ∧
        (∀ v : (Fin N → Bool) → ℂ,
          v = ∑ S : {S : Finset (Fin (N + 1)) // Even S.card},
            (∑ η : Fin N → Bool, star (ψ S η) * v η) • ψ S) ∧
        (4 * (β - betaStar β) < γ ⟨0, Nat.zero_lt_succ N⟩ + γ ⟨1, Nat.succ_lt_succ hN⟩)) := by
  refine ⟨fun β hβ => ?_, fun ρ k h0 h1 => Proofs.robin_phase_deriv_bounds h0 h1,
    fun N r0 rN v hr0 hrN hv => Proofs.robinLaplacian_pos_def hr0 hrN hv,
    fun N W R hW hR hNa => Proofs.robin_physical_exact_spacing_and_basis hW hR hNa,
    fun N β hN hβ => Proofs.stripTransfer0_free_fermion_spectrum hN hβ⟩
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have h1 := Proofs.cosh_mul_cosh_sub_one_eq_cosh_sub hβ0
  have h2 := Proofs.rho0_eq_exp_neg_two_mul_coth hβ0
  have h3 := Proofs.robin_boundary_params_pos hβ
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2⟩

/-- **Lemma 2.3 (`str:ghs`, Uniform finite-$R$ and infinite-volume GHS, vacuum, and finite-box
magnetization core).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves: (1) finite-box magnetization `d^{-1/8}` bound from RSW + two-point decay;
(2) double-integral vacuum energy bound `f(v) ≤ C₁ v + (1/2) A v²`;
(3) finite-volume GHS concavity bound on any ferromagnetic finite Ising graph;
(4) infinite-volume ferromagnetic Ising (`LatticeGibbs`) GHS covariance antitonicity,
    plus-box covariance domination, nonpositive third cumulant, and magnetization increment
    susceptibility bound (`External/FoundationA/State.lean`). -/
theorem lemma_2_3 :
    (∀ c_RSW C d m_d : ℝ, 0 < c_RSW → 0 ≤ C → 0 < d → 0 ≤ m_d →
      c_RSW * m_d ^ 2 ≤ C * d ^ (-1 / 4 : ℝ) →
      m_d ≤ Real.sqrt (C / c_RSW) * d ^ (-1 / 8 : ℝ)) ∧
    (∀ (f f' f'' : ℝ → ℝ) (v C₁ A : ℝ), 0 ≤ v → f 0 = 0 → f' 0 ≤ C₁ →
      (∀ x ∈ Set.Icc 0 v, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc 0 v, HasDerivAt f' (f'' x) x) →
      (∀ x ∈ Set.Icc 0 v, f'' x ≤ A) →
      f v ≤ C₁ * v + (1 / 2) * A * v ^ 2) ∧
    (∀ (n : ℕ) (β : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (v : Fin n),
      0 ≤ β → IsFerromagnetic J → 0 ≤ r →
      isingExpect β J (fun _ => r) (isingSpinProd {v}) ≤
        β * r * ∑ w : Fin n, isingSpinCov β J 0 {v} {w}) ∧
    (∀ (S : Type) [DecidableEq S] (J : S → S → ℝ) (h k : S → ℝ),
      Ferro J → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ k x) →
      (∀ b x y, LatticeGibbs.cov (LatticeGibbs.state J b k) (coord x) (coord y) ≤
        LatticeGibbs.cov (LatticeGibbs.state J b h) (coord x) (coord y)) ∧
      (∀ (Λ : Finset S) (x y : S), x ∈ Λ → y ∈ Λ →
        LatticeGibbs.cov (boxMean J .plus h Λ) (coord x) (coord y) ≤
          LatticeGibbs.cov (LatticeGibbs.state J .plus h) (coord x) (coord y)) ∧
      (∀ b x y z, third (LatticeGibbs.state J b h) (coord x) (coord y) (coord z) ≤ 0) ∧
      (∀ (x : S) (t : ℝ), 0 ≤ t →
        Summable (fun y => LatticeGibbs.cov (LatticeGibbs.state J .plus h) (coord x) (coord y)) →
        0 ≤ LatticeGibbs.state J .plus (fun v => h v + t) (coord x) -
              LatticeGibbs.state J .plus h (coord x) ∧
        LatticeGibbs.state J .plus (fun v => h v + t) (coord x) -
              LatticeGibbs.state J .plus h (coord x) ≤
          t * ∑' y, LatticeGibbs.cov (LatticeGibbs.state J .plus h) (coord x) (coord y))) :=
  ⟨fun _ _ _ _ hc hC hd hm hb => Proofs.box_mag_of_rsw_two_point hc hC hd hm hb,
   fun _ _ _ _ _ _ hv h0 h'0 hf hf' hb => Proofs.vacuum_energy_double_integral hv h0 h'0 hf hf' hb,
   fun _ _ _ _ v hβ hJ hr => Proofs.pocket_magnetization_le_ghs hβ hJ hr v,
   fun _ _ _ _ _ hJ hh hk =>
     ⟨fun b x y => ghs_cov_antitone hJ hh hk b x y,
      fun _ _ _ hx hy => plus_cov_le_state hJ hh hx hy,
      fun b x y z => state_ghs hJ hh b x y z,
      fun x _ ht hs => ghs_mag_deriv_bound hJ hh x ht hs⟩⟩

/-- **Lemma 2.4 (`str:ims`, Smooth IMS localization and resolvent headroom core).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves: (1) exact finite-dimensional matrix IMS double-commutator identity;
(2) pointwise `η`-identity `χ₁² + (1 - χ₂)² = 2(1 - χ₂)`;
(3) unimodal IMS headroom `0.1 (1 - e^{-E/(2R)}) ≤ 1 - 1.05 μ / R - c₂₀ e^{-19 E / (20 R)}`;
(4) discrete resolvent kernel bound and logarithmic gap inequality `a ≤ -R log(1 - a/R)`. -/
theorem lemma_2_4 :
    (∀ (n : ℕ) (X Y T : Matrix (Fin n) (Fin n) ℝ), X * X + Y * Y = 1 →
      T = X * T * X + Y * T * Y +
        (1 / 2 : ℝ) • (Proofs.matComm X (Proofs.matComm X T) +
          Proofs.matComm Y (Proofs.matComm Y T))) ∧
    (∀ χ₁ χ₂ : ℝ, χ₁ ^ 2 + χ₂ ^ 2 = 1 → χ₁ ^ 2 + (1 - χ₂) ^ 2 = 2 * (1 - χ₂)) ∧
    (∀ E R c20 : ℝ, 200 * mu ≤ R → 1.2 * mu ≤ E → 0 < c20 → c20 ≤ 1 + (0.02 * mu) / R →
      0.1 * (1 - Real.exp (-E / (2 * R))) ≤
        1 - 1.05 * mu / R - c20 * Real.exp (-(19 / 20) * (E / R))) ∧
    (∀ t : ℝ, 0 < t →
      Real.exp (-t) / (1 - Real.exp (-(t / 2))) ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t))) ∧
    (∀ R a : ℝ, 0 < R → a < R → a ≤ -R * Real.log (1 - a / R)) :=
  ⟨fun _ _ _ _ h => Proofs.operator_ims_identity h,
   fun _ _ h => Proofs.ims_eta_identity h,
   fun _ _ _ hR hE hc0 hc1 => Proofs.ims_unimodal_headroom hR hE hc0 hc1,
   fun _ ht => Proofs.discrete_resolvent_kernel_le ht,
   fun _ _ hR haR => Proofs.neg_mul_log_one_sub_div_ge hR haR⟩

/-- **Lemma 2.5 (`str:bb`, Algebraic reflection decomposition, concrete Majorana conjugation,
rank-2 commutators, and momentum-shell bounds).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Exports:
1. Algebraic reflection identities (`Kᵀ = -K`, `C = (1 - K) S̃ = S̃(1 + K)`, `C² = 1 + Kᵀ K`,
   `S̃ K = -K S̃ = -B - B C B`) for symmetric anticommuting `A, B` with `C = A⁻¹`, `A + B = S̃`,
   `S̃² = 1`, exact rank-2 commutators `[L_N, sgn_x]` and `[S_1, S_x]`, and scalar dyadic shell
   sums (`≤ 10 (2^j)^{1/8}` and `≤ 8`).
2. Concrete finite-`N` Majorana conjugation `spinOpX N x * γ̃_a * spinOpX N x = (matSx2 N x a a) • γ̃_a`
   and exact rank-2 commutator `[kaufmanM2 N β, matSx2 N x]` (`str:Mcomm`). (The concrete `M₂`
   eigenbasis `{e_m^+, e_m^-}`, `reflA/B/Stilde`, Parseval `str:parseval`, infinite telescoping
   `HasSum` `str:Btel`, and exact Fock-space `H₂` action `str:bb2` are proved in
   `Proofs/StripReflection.lean` and not exported in `lemma_2_5`; `(str:bb4)` and `|det A_x| = m_x^2 > 0`
   are omitted.)
3. Concrete dyadic momentum-shell bounds: unconditional `(str:Sshell)`
   `‖P_{J_ℓ} S̃_x P_{J_j}‖_{op} ≤ 270 (min(2^j,2^ℓ)/max(2^j,2^ℓ))^{1/2}`, plus `(str:Cshell)`,
   `(str:BClow)`, and `B₁^{n/2} C H₁^{-1/4}` taking `C = (1 - K) S̃` and `(str:Khs)` as hypotheses. -/
theorem lemma_2_5 :
    (∀ (n : ℕ) (A B C Stilde : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A → Bᵀ = B → A * B + B * A = 0 → C * A = 1 → A * C = 1 →
      A + B = Stilde → Stilde * Stilde = 1 →
      let K := -(C * B)
      Kᵀ = -K ∧
      C = (1 - K) * Stilde ∧ C = Stilde * (1 + K) ∧
      Stilde * K = -(K * Stilde) ∧ Stilde * K = -B - B * C * B ∧
      C * C = 1 + Kᵀ * K) ∧
    (∀ (N x : ℕ) (r0 rN : ℝ), 1 ≤ x → x ≤ N →
      let ex : Fin (N + 1) → ℝ := fun i => if i.val = x then 1 else 0
      let exm : Fin (N + 1) → ℝ := fun i => if i.val = x - 1 then 1 else 0
      Proofs.robinLaplacian N r0 rN * Proofs.sgnMat N x -
        Proofs.sgnMat N x * Proofs.robinLaplacian N r0 rN =
        Proofs.rankOne (ex - exm) exm - Proofs.rankOne exm (ex - exm)) ∧
    (∀ (N x : ℕ) (c s : ℝ) (_ : 1 ≤ x) (_ : x ≤ N),
      Proofs.matS1 N c s * Proofs.matSx N x - Proofs.matSx N x * Proofs.matS1 N c s =
        (2 * s) • (Proofs.rankOne (Proofs.stdVec N ⟨2 * x, by omega⟩)
            (Proofs.stdVec N ⟨2 * x - 1, by omega⟩) -
          Proofs.rankOne (Proofs.stdVec N ⟨2 * x - 1, by omega⟩)
            (Proofs.stdVec N ⟨2 * x, by omega⟩))) ∧
    (∀ j : ℕ,
      Summable (fun ℓ : ℕ => ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)) ∧
      ∑' ℓ : ℕ, ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
        10 * ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) ∧
    (∀ j : ℕ,
      Summable (fun ℓ : ℕ =>
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)) ∧
      ∑' ℓ : ℕ,
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤ 8) ∧
    (∀ (N : ℕ) (x : Fin (N + 1)), 1 ≤ x.val → ∀ a : Fin (2 * (N + 1)),
      Proofs.spinOpX N x * Proofs.jwGammaTilde N a * Proofs.spinOpX N x =
        (Proofs.matSx2 N x.val a a : ℂ) • Proofs.jwGammaTilde N a) ∧
    (∀ (N x : ℕ) (hx1 : 1 ≤ x) (hxN : x ≤ N) (β : ℝ),
      let a1 := (Proofs.kaufmanS2 N (β / 2)).mulVec (Proofs.stdVec2 N ⟨2 * x - 1, by omega⟩)
      let a2 := (Proofs.kaufmanS2 N (β / 2)).mulVec (Proofs.stdVec2 N ⟨2 * x, by omega⟩)
      Proofs.kaufmanM2 N β * Proofs.matSx2 N x - Proofs.matSx2 N x * Proofs.kaufmanM2 N β =
        (2 * Real.sinh (2 * betaStar β)) • (Proofs.rankOne a2 a1 - Proofs.rankOne a1 a2)) ∧
    (∀ (N x : ℕ) (_ : 1 ≤ x) (_ : x ≤ N) (W R r0 rN : ℝ),
      1 ≤ W → 0 < R →
      ∀ (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
        (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi) →
        (∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
          Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m) →
        (∀ m : Fin (N + 1),
          (Proofs.robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m) →
        (∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0) →
        (∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R)) →
        (∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
          |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
            2 * k m / Real.sqrt (W * R)) →
        ∀ (j ℓ : ℕ) (v : Fin (N + 1) → ℝ),
          Proofs.l2Norm ((Proofs.shellProj (Proofs.momShell R k ℓ) *
            Proofs.reflStilde N w x * Proofs.shellProj (Proofs.momShell R k j)).mulVec v) ≤
            270 * (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) *
              Proofs.l2Norm v) ∧
    (∀ (N x : ℕ) (_ : 1 ≤ x) (_ : x ≤ N) (W R r0 rN C_K : ℝ),
      1 ≤ W → 16 ≤ R → 0 ≤ C_K →
      ∀ (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
        (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi) →
        (∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
          Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m) →
        (∀ m : Fin (N + 1),
          (Proofs.robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m) →
        (∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0) →
        (∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R)) →
        (∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
          |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
            2 * k m / Real.sqrt (W * R)) →
        ∀ (C K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
          C = (1 - K) * Proofs.reflStilde N w x →
          (∀ m : ℕ, 1 ≤ m →
            Proofs.hsNormSq (Proofs.matB1Pow N (betaR R) k ((m : ℝ) / 2) * K *
              Proofs.matB1Pow N (betaR R) k ((m : ℝ) / 2)) ≤
              C_K * (max (R / (m : ℝ)) 1) ^ (1 / 4 : ℝ) *
                Real.exp (-(2 * kappaR R * (m : ℝ) / R))) →
          ∀ (n : ℕ), 1 ≤ n →
            let C_Cs := 1 + 2700 * Real.sqrt (2 * Real.exp 12 * C_K)
            let P1low := Proofs.shellProj (Finset.univ.filter fun m : Fin (N + 1) =>
              R * Proofs.modeGamma (betaR R) (k m) ≤ (9 / 5 : ℝ) * kappa)
            (∀ (j : ℕ) (v : Fin (N + 1) → ℝ),
              Proofs.l2Norm ((Proofs.matB1Pow N (betaR R) k ((n : ℝ) / 2) * C *
                Proofs.shellProj (Proofs.momShell R k j)).mulVec v) ≤
                C_Cs * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
                  Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * Proofs.l2Norm v) ∧
            (∀ v : Fin (N + 1) → ℝ,
              Proofs.l2Norm ((Proofs.matB1Pow N (betaR R) k ((n : ℝ) / 2) * C * P1low).mulVec v) ≤
                (2 * C_Cs) * (max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) *
                  Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * Proofs.l2Norm v) ∧
            (∀ v : Fin (N + 1) → ℝ,
              Proofs.l2Norm ((Proofs.matB1Pow N (betaR R) k ((n : ℝ) / 2) * C *
                Proofs.matH1NegQuarter N R k).mulVec v) ≤
                (20 * C_Cs) * (max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) *
                  Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * Proofs.l2Norm v)) := by
  refine ⟨fun _ A B C S hA hB hAB hCA hAC hsum hSsq => ?_,
    fun N x r0 rN hx1 hxN => Proofs.robinLaplacian_comm_sgnMat N x r0 rN hx1 hxN,
    fun N x c s hx1 hxN => Proofs.matS1_comm_matSx N x c s hx1 hxN,
    fun j => ⟨Proofs.summable_dyadic_shell_weighted j, Proofs.dyadic_shell_weighted_sum_le j⟩,
    fun j => ⟨Proofs.summable_dyadic_shell_unweighted j, Proofs.dyadic_shell_unweighted_sum_le j⟩,
    fun _ _ hx a => Proofs.spinOpX_conj_jwGammaTilde hx a,
    fun _ _ hx1 hxN β => Proofs.kaufmanM2_comm_matSx2 hx1 hxN β,
    fun _ _ hx1 hxN _ _ _ _ hW hR _ _ hk hk_step hw_eig hw_ortho hw_linf hw_diff j ℓ v =>
      Proofs.reflStilde_shell_opNorm_le hx1 hxN hW hR hk hk_step hw_eig hw_ortho hw_linf hw_diff j ℓ v,
    fun _ _ hx1 hxN _ _ _ _ _ hW hR hCK _ _ hk hk_step hw_eig hw_ortho hw_linf hw_diff C K hCK_rel hKhs n hn => ?_⟩
  · have hsk := Proofs.skew_K hA hB hAB hCA hAC
    have h1 := Proofs.exact_reflection_decomposition hA hB hAB hCA hAC hsum hSsq
    have hsq : A * A + B * B = 1 := by
      have hmul : (A + B) * (A + B) = 1 := by rw [hsum, hSsq]
      have hexp : (A + B) * (A + B) = A * A + B * B + (A * B + B * A) := by
        simp [Matrix.add_mul, Matrix.mul_add, add_assoc, add_left_comm, add_comm]
      rw [hAB, add_zero] at hexp
      rw [← hexp, hmul]
    have h2 := Proofs.sq_C_eq_one_add_K_transpose_mul_K hA hB hsq hAB hCA hAC
    exact ⟨hsk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
  · have hBC := Proofs.reflC_BClow_opNorm_le hx1 hxN hW hR hCK hk hk_step hw_eig hw_ortho
      hw_linf hw_diff C K hCK_rel hKhs hn
    exact ⟨fun j v => Proofs.reflC_shell_opNorm_le hx1 hxN hW (by linarith) hCK hk hk_step
      hw_eig hw_ortho hw_linf hw_diff C K hCK_rel hKhs hn j v, hBC.1, hBC.2⟩

/-- **Lemma 2.6 (`str:pos`, Two-wall reflection sum and scalar dyadic / exponential tail sums).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves: (1) exact two-wall reflection sum `∑_{x=1}^N (sgn_x(j₁) sgn_x(j₂) - 1) = -2 |j₂ - j₁|`;
(2) summability and bound `≤ 20 x^{1/8}` (`x ≥ 1`) for the scalar dyadic sum from Lemma 2.5(iii);
(3) summability and bound `≤ 1/x` (`x > 0`) for the exponential tail sum from Lemma 4.1(i). -/
theorem lemma_2_6 :
    (∀ N j₁ j₂ : ℕ, j₁ ≤ N → j₂ ≤ N →
      ∑ x ∈ Finset.Icc 1 N, (Proofs.sgnVal x j₁ * Proofs.sgnVal x j₂ - 1) =
        -2 * |(j₂ : ℝ) - (j₁ : ℝ)|) ∧
    (∀ x : ℝ, 1 ≤ x →
      Summable (fun j : ℕ => (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ)) ∧
      ∑' j : ℕ, (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) ≤ 20 * x ^ (1 / 8 : ℝ)) ∧
    (∀ x : ℝ, 0 < x →
      Summable (fun m : ℕ => Real.exp (-x * ((m + 1 : ℕ) : ℝ))) ∧
      ∑' m : ℕ, Real.exp (-x * ((m + 1 : ℕ) : ℝ)) ≤ 1 / x) :=
  ⟨fun N j₁ j₂ h1 h2 => Proofs.two_wall_reflection_sum N j₁ j₂ h1 h2,
   fun x hx => ⟨Proofs.summable_dyadic_H1_neg_quarter x, Proofs.dyadic_H1_neg_quarter_sum_le hx⟩,
   fun _ hx => ⟨Proofs.summable_exp_neg_mul_succ hx, Proofs.tsum_exp_neg_mul_succ_le hx⟩⟩

/-- **Lemma 2.7 (`str:qultra`, 1D Robin-slice Airy variational lower bound (Case 1 and Case 2,
for real `C¹` functions) and McCoy–Wu rescaling from the proof of Lemma 2.7(i)).**
The Fock-space operator inequality `⟨u₁, (H₀ - u V_bulk) u₁⟩ ≥ μ + (λ₁ - o_u(1)) u^{2/3}` of
Lemma 2.7(i) and parts (ii)–(iii) are omitted.
UNCONDITIONAL (zero input structures, zero custom axioms). -/
theorem lemma_2_7 :
    (∀ x : ℝ,
      Summable (fun n : ℕ => airyA n * x ^ (3 * n)) ∧
      Summable (fun n : ℕ => airyB n * x ^ (3 * n + 1)) ∧
      HasDerivAt (fun t => deriv airyAi t) (x * airyAi x) x) ∧
    ((3 / 2 : ℝ) ≤ airyFirstZero ∧ airyFirstZero ≤ 39 / 10 ∧ airyFirstZero < 4 ∧
      airyAi (-airyFirstZero) = 0 ∧
      (∀ x : ℝ, -airyFirstZero < x → 0 < airyAi x) ∧
      (∀ x : ℝ, 0 < x → Proofs.airyAi' x < 0)) ∧
    (∀ (L : ℝ) (φ φ' : ℝ → ℝ),
      0 < L →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) ∧
    (∀ u : ℝ, 0 < u →
      let a_u := (2 * M0 * kappa * u) ^ (-(1 / 3 : ℝ))
      airyFirstZero / (kappa * a_u ^ 2) = lambda1 * u ^ (2 / 3 : ℝ)) ∧
    (∀ (α L : ℝ) (φ φ' : ℝ → ℝ), 4 ≤ α → 0 < L → L ≤ α ^ 2 / 2 →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2) ∧
    (∀ (α L : ℝ) (φ φ' : ℝ → ℝ), 4 ≤ α → 0 < L →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      (airyFirstZero - (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2) :=
  ⟨fun x => ⟨Proofs.summable_airyF x, Proofs.summable_airyG x, Proofs.airyAi_ode x⟩,
   ⟨Proofs.airyFirstZero_ge_three_halves, Proofs.airyFirstZero_le_39_10,
    Proofs.airyFirstZero_lt_four, Proofs.airyAi_neg_airyFirstZero,
    fun _ hx => Proofs.airyAi_pos_of_gt_neg_airyFirstZero hx,
    fun _ hx => Proofs.airyAi'_neg_of_pos hx⟩,
   fun _ _ _ hL0 hφ hφ0 hφL hc => Proofs.airy_dirichlet_picone_all hL0 hφ hφ0 hφL hc,
   fun _ hu => (Proofs.airy_rescaling_identities hu).2.2,
   fun _ _ _ _ hα hL0 hL hφ hφ0 hc => Proofs.airy_robin_case1_unconditional hα hL0 hL hφ hφ0 hc,
   fun _ _ _ _ hα hL0 hφ hφ0 hc => Proofs.airy_robin_slice_lower_bound hα hL0 hφ hφ0 hc⟩

/-- **Lemma 2.8 (`str:p4`, Scalar ray integral and block contraction factor).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves `∫_0^{1/2} e^{-ts/4} (a/(s + a)) ds ≤ 4 / t` for `t, a > 0`, and for the block length
`ℓ = (40 / (c₀ κ)) log(1 / u)` with `c₀, κ > 0`, `0 < u ≤ 1`, `κ_R ≥ (3/4) κ`, and
`δ ≥ (1/2) u^{5/4}`, proves `δ^{-3/4} e^{-c₀ κ_R ℓ} ≤ 2^{3/4} u^{465/16}`. -/
theorem lemma_2_8 :
    (∀ t a : ℝ, 0 < t → 0 < a →
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(t * s / 4)) * (a / (s + a)) ≤ 4 / t) ∧
    (∀ c0 κ κR u δ ℓ : ℝ, 0 < c0 → 0 < κ → 0 < u → u ≤ 1 →
      (3 / 4) * κ ≤ κR → (1 / 2) * u ^ (5 / 4 : ℝ) ≤ δ →
      ℓ = (40 / (c0 * κ)) * Real.log (1 / u) →
      δ ^ (-3 / 4 : ℝ) * Real.exp (-(c0 * κR * ℓ)) ≤
        (2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (465 / 16 : ℝ)) :=
  ⟨fun _ _ ht ha => Proofs.combes_thomas_ray_integral_le ht ha,
   fun _ _ _ _ _ _ hc0 hκ hu0 hu1 hκR hδ hℓ =>
     Proofs.combes_thomas_block_contraction hc0 hκ hu0 hu1 hκR hδ hℓ⟩

/-! ## Section 3: Uniform Wall-Pinning Bound -/

/-- **Proposition 3.1 (`pin:main`, Uniform wall-pinning bound & padded tile-animal specialization).**
Under `inp : WallPinningBridge`, establishes:
1. Finite-volume all-plus monotonicity and infinite-volume `LatticeGibbs` Griffiths II monomial
   monotonicity under coupling and field increases (unconditional);
2. For a `2 D_W`-padded tile animal with `D_W = (2 / c) log(1 / u)` and `0 < u ≤ exp(-2 c)`
   (ensuring `D_W ≥ 4` and `u ≤ e^{-1}`), `pinRatioSq ≤ exp(C' M + C' u log(1/u) M (T₀+L₀) + C' u (log(1/u))² M)`. -/
theorem proposition_3_1 (inp : WallPinningBridge) :
    ((∀ (n : ℕ) (β : ℝ) (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ) (h₁ h₂ : Fin n → ℝ) (W : Finset (Fin n)),
        0 ≤ β → IsFerromagnetic J₁ → (∀ i j, i ≠ j → J₁ i j ≤ J₂ i j) →
        (∀ x, 0 ≤ h₁ x) → (∀ x, h₁ x ≤ h₂ x) →
        isingExpect β J₁ h₁ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0) ≤
        isingExpect β J₂ h₂ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0)) ∧
      (∀ (S : Type) [DecidableEq S] (J K : S → S → ℝ) (h k : S → ℝ) (b : Boundary) (A : Finset S),
        Ferro J → Ferro K → (∀ x y, J x y ≤ K x y) →
        (∀ x, 0 ≤ h x) → (∀ x, h x ≤ k x) →
        LatticeGibbs.state J b h (monomial A) ≤ LatticeGibbs.state K b k (monomial A))) ∧
    (∃ C' > 0, ∀ u M K nW lW T0 L0 : ℝ,
      0 < u → u ≤ min (Real.exp (-1)) (Real.exp (-(2 * inp.c_pin))) →
      0 ≤ M → 0 ≤ T0 + L0 → 0 ≤ K → K ≤ 4 * M → 0 ≤ nW → nW ≤ 8 * M →
      0 ≤ lW → lW ≤ 3 * M * (T0 + L0) →
      inp.pinRatioSq u K nW lW (wallPadding inp.c_pin u) ≤
        Real.exp (C' * M + C' * u * Real.log (1 / u) * M * (T0 + L0) +
          C' * u * (Real.log (1 / u)) ^ 2 * M)) := by
  refine ⟨⟨fun _ _ _ _ _ _ W hβ hJ₁ hJle hh₁ hhle => by
      convert Proofs.prob_all_plus_mono_griffiths hβ hJ₁ hJle hh₁ hhle W,
      fun _ _ _ _ _ _ b A hJ hK hJK hh hk => state_monomial_mono hJ hK hJK hh hk b A⟩, ?_⟩
  let C' : ℝ := max (4 * Real.log 16)
    (max (3 * inp.C_pin + 6 * inp.C_pin / inp.c_pin)
      (16 * inp.C_pin / inp.c_pin + 32 * inp.C_pin / inp.c_pin ^ 2))
  have hC'_pos : 0 < C' := by
    have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', hC'_pos, fun u M K nW lW T0 L0 hu0 hu_le hM hT0L0 hK0 hK hnW hnW_le hlW hlW_le => ?_⟩
  have hu_e : u ≤ Real.exp (-1) := le_trans hu_le (min_le_left _ _)
  have hu_1 : u < 1 := lt_of_le_of_lt hu_e (Real.exp_lt_one_iff.mpr (by norm_num))
  have hu_c : u ≤ Real.exp (-(2 * inp.c_pin)) := le_trans hu_le (min_le_right _ _)
  have hDW4 : 4 ≤ wallPadding inp.c_pin u := by
    unfold wallPadding
    have hlog_ge : 2 * inp.c_pin ≤ Real.log (1 / u) := by
      rw [one_div, Real.log_inv]
      have hlu : Real.log u ≤ -(2 * inp.c_pin) := by
        calc Real.log u ≤ Real.log (Real.exp (-(2 * inp.c_pin))) :=
              Real.log_le_log hu0 hu_c
          _ = -(2 * inp.c_pin) := Real.log_exp _
      linarith
    have hmul : (2 / inp.c_pin) * (2 * inp.c_pin) ≤ (2 / inp.c_pin) * Real.log (1 / u) :=
      mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (by norm_num) inp.hc_pin.le)
    have h4 : (2 / inp.c_pin) * (2 * inp.c_pin) = 4 := by
      field_simp [ne_of_gt inp.hc_pin]; ring
    linarith
  have h1 := inp.pin_general u K nW lW (wallPadding inp.c_pin u) hu0 hu_1 hDW4
    hK0 hnW hlW
  have h2 := Proofs.wall_pinning_tile_animal_exact inp.hC_pin inp.hc_pin hu0 hu_e hM hT0L0
    hK hnW hnW_le hlW hlW_le
  exact le_trans h1 h2

/-! ## Section 4: Boundary Dual Correlations and Zigzag-Tube Decay -/

/-- **Lemma 4.1 (`tub:stripbdry`, Full polar-factor Bogoliubov contraction and scalar fermion bounds).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves: (1) full polar-factor Bogoliubov contraction from `B = P * Q`, `Pᵀ = P`, `P > 0`,
`Qᵀ * Q = 1`, `⟨x, B x⟩ > 0`;
(2) scalar half-plane fermion sum `≤ 4 e^{2β} / R` and square-root boundary arm bound;
(3) scalar ground-state energy bound `γ₁ < κ_R/R + π² R / (2 κ_R H²)`. -/
theorem lemma_4_1 :
    (∀ (n : ℕ) (B P Q : Matrix (Fin n) (Fin n) ℝ),
      B = P * Q →
      Pᵀ = P →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < Proofs.realQuad P x) →
      Qᵀ * Q = 1 →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < Proofs.realQuad B x) →
      let U : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q + 1)
      let V : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q - 1)
      ∃ Uinv : Matrix (Fin n) (Fin n) ℝ,
        U * Uinv = 1 ∧ Uinv * U = 1 ∧
        ∀ z : Fin n → ℝ, z ≠ 0 →
          (∑ i : Fin n, ((V * Uinv).mulVec z i) ^ 2) < (∑ i : Fin n, (z i) ^ 2)) ∧
    (∀ (H : ℕ) (β R : ℝ) (c γ : ℕ → ℝ), 1 ≤ H → 0 < R →
      (∀ m ∈ Finset.range (H + 1), c m ^ 2 ≤ 8 / (H : ℝ)) →
      (∀ m ∈ Finset.range (H + 1), ((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) ≤ γ m) →
      Real.exp (2 * β) *
        (∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m)) ≤
        4 * Real.exp (2 * β) / R) ∧
    (∀ c_RSW C0 R p : ℝ, 0 < c_RSW → 0 ≤ C0 → 0 < R → 0 ≤ p →
      c_RSW * p ^ 2 ≤ C0 / R → p ≤ Real.sqrt (C0 / c_RSW) / Real.sqrt R) ∧
    (∀ γ1 κR R H : ℝ, 0 ≤ γ1 → 0 < κR → 0 < R → 0 < H →
      Real.cosh γ1 < Real.cosh (κR / R) + Real.pi ^ 2 / (2 * H ^ 2) →
      γ1 < κR / R + Real.pi ^ 2 * R / (2 * κR * H ^ 2)) :=
  ⟨fun _ _ _ _ hBPQ hPsymm hPpos hQorth hBpos =>
     Proofs.polar_factor_bogoliubov_contraction hBPQ hPsymm hPpos hQorth hBpos,
   fun _ _ _ _ _ hH hR hc hγ => Proofs.halfplane_fermion_sum_le hH hR hc hγ,
   fun _ _ _ _ hc hC0 hR hp hb => Proofs.bdry_arm_prob_le hc hC0 hR hp hb,
   fun _ _ _ _ hγ1 hκR hR hH hlt => Proofs.gamma1_upper_bound hγ1 hκR hR hH hlt⟩

/-- **Proposition 4.2 (`tub:main`, Zigzag-tube covariance decay & exterior-square zero-loss gap).**
Under `strip : NarrowStripBridge` and `tube : ZigzagTubeBridge` (published `DCGP` Thm 1.3,
`BalianBrezin`, `FKG`, `GHS`, `NewmanGauss` inputs plus the strip-to-tube transfer interface),
combines Theorem 2.1 with the unconditional exterior-square zero-loss tensor-product gap and
Markov wide-slab bound to prove uniform zigzag-tube covariance decay (4.1). -/
theorem proposition_4_2 (strip : NarrowStripBridge) (tube : ZigzagTubeBridge strip) :
    (∀ (q : ℕ) (r : Fin q → ℝ) (lam : ℝ) (c : Finset (Fin q) → ℝ),
      (∀ a, 0 ≤ r a) → (∀ a, r a ≤ lam) → lam ≤ 1 → (∀ S, 0 ≤ c S) →
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.Nonempty),
          (∏ a ∈ S, r a) ^ 2 * c S) ≤
        lam ^ 2 *
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.Nonempty), c S)) ∧
    (∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∃ Cu R0 : ℝ, 0 ≤ Cu ∧ 1 ≤ R0 ∧
        ∀ (N M : ℕ) (R : ℝ), 4 ≤ N →
          (M : ℝ) < animalThreshold u ((N : ℝ) * slabHeight u) →
          R0 ≤ R →
          tube.covTube u R ((N : ℝ) * slabHeight u) M ≤
            Cu * Real.exp (-((mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) *
                ((N : ℝ) * slabHeight u)) +
              tube.C_tub * u ^ (17 / 24 : ℝ) * ((N : ℝ) * slabHeight u))) := by
  refine ⟨fun _ _ _ _ hr0 hrle hlam hc => Proofs.tensor_product_zero_loss_gap hr0 hrle hlam hc, ?_⟩
  intro ε hε
  obtain ⟨u₀, hu₀, hstrip⟩ := (theorem_2_1 strip).2 ε hε
  refine ⟨min u₀ 1, lt_min hu₀ zero_lt_one, fun u hu0 hu_le => ?_⟩
  have hu_u0 : u ≤ u₀ := le_trans hu_le (min_le_left _ _)
  have hu_1 : u ≤ 1 := le_trans hu_le (min_le_right _ _)
  exact tube.tube_transfer u (mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) hu0 hu_1
    (fun W hW1 hW2 => hstrip u hu0 hu_u0 W hW1 hW2)

/-! ## Section 5: Gauge Invariance and Uniform Box-to-Box Dual Decay -/

/-- **Lemma 5.1 (`dua:gauge`, Constructive `ℤ₂`-cocycle box gauge and finite-volume Ising invariance
with arbitrary outside-spin / boundary conditioning field `h`).**
UNCONDITIONAL (zero input structures, zero custom axioms).
For every flat `ℤ₂`-cocycle `c : BoxCocycle M N` on `Fin (M + 1) × Fin (N + 1)`, constructs an
explicit `±1`-valued gauge function `τ = boxGauge c` eliminating frustration on every horizontal
and vertical edge, preserving the DRC equality condition on both horizontal and vertical edges,
leaving the zero-field partition function invariant and multiplying every spin correlation by
`∏_{p ∈ A} τ_p`, AND for arbitrary external/boundary-conditioning field `h : V → ℝ` (such as the
field induced by conditioned spins outside the box), proving exact partition-function equality
`Z(J_frust, h) = Z(J_0, boxGaugeField c h)`, exact expectation pushforward
`E_{J_frust, h}[F ∘ boxGaugeFlip c] = E_{J_0, boxGaugeField c h}[F]` (intertwining frustrated
and unfrustrated interior DRC edge-agreement indicators identically), and spin-correlation gauge
transformation `⟨σ_A⟩_{J_frust, h} = (∏_{p ∈ A} τ_p) ⟨σ_A⟩_{J_0, boxGaugeField c h}`. -/
theorem lemma_5_1 (M N : ℕ) (c : Proofs.BoxCocycle M N) :
    (∀ i j, Proofs.boxGauge c i j * Proofs.boxGauge c i j = 1) ∧
    (∀ i (j : Fin N), Proofs.boxGauge c i j.castSucc * Proofs.boxGauge c i j.succ = c.epsV i j) ∧
    (∀ (i : Fin M) j, Proofs.boxGauge c i.castSucc j * Proofs.boxGauge c i.succ j = c.epsH i j) ∧
    (∀ (i : Fin M) j (su sv : ℝ),
      c.epsH i j * su * sv =
        (Proofs.boxGauge c i.castSucc j * su) * (Proofs.boxGauge c i.succ j * sv) ∧
      (Proofs.boxGauge c i.castSucc j * su = Proofs.boxGauge c i.succ j * sv ↔
        su = c.epsH i j * sv)) ∧
    (∀ i (j : Fin N) (su sv : ℝ),
      c.epsV i j * su * sv =
        (Proofs.boxGauge c i j.castSucc * su) * (Proofs.boxGauge c i j.succ * sv) ∧
      (Proofs.boxGauge c i j.castSucc * su = Proofs.boxGauge c i j.succ * sv ↔
        su = c.epsV i j * sv)) ∧
    (∀ (β w : ℝ),
      isingPartition β (Proofs.boxFrustratedCoupling c w) 0 =
        isingPartition β (Proofs.boxGridCoupling M N w) 0 ∧
      ∀ A : Finset (Fin (M + 1) × Fin (N + 1)),
        isingExpect β (Proofs.boxFrustratedCoupling c w) 0 (isingSpinProd A) =
          (∏ p ∈ A, Proofs.boxGauge c p.1 p.2) *
            isingExpect β (Proofs.boxGridCoupling M N w) 0 (isingSpinProd A)) ∧
    (∀ (β w : ℝ) (h : Fin (M + 1) × Fin (N + 1) → ℝ),
      isingPartition β (Proofs.boxFrustratedCoupling c w) h =
        isingPartition β (Proofs.boxGridCoupling M N w) (Proofs.boxGaugeField c h) ∧
      (∀ F : (Fin (M + 1) × Fin (N + 1) → Bool) → ℝ,
        isingExpect β (Proofs.boxFrustratedCoupling c w) h (fun ω => F (Proofs.boxGaugeFlip c ω)) =
          isingExpect β (Proofs.boxGridCoupling M N w) (Proofs.boxGaugeField c h) F) ∧
      (∀ A : Finset (Fin (M + 1) × Fin (N + 1)),
        isingExpect β (Proofs.boxFrustratedCoupling c w) h (isingSpinProd A) =
          (∏ p ∈ A, Proofs.boxGauge c p.1 p.2) *
            isingExpect β (Proofs.boxGridCoupling M N w) (Proofs.boxGaugeField c h)
              (isingSpinProd A)) ∧
      (∀ ω i j, Proofs.unfrustratedEdgeAgreeH (Proofs.boxGaugeFlip c ω) i j ↔
        Proofs.frustratedEdgeAgreeH c ω i j) ∧
      (∀ ω i j, Proofs.unfrustratedEdgeAgreeV (Proofs.boxGaugeFlip c ω) i j ↔
        Proofs.frustratedEdgeAgreeV c ω i j)) :=
  ⟨Proofs.boxGauge_sq c, Proofs.boxGauge_vert c, Proofs.boxGauge_horiz c,
   fun i j _ _ => Proofs.gauge_eliminates_frustration_and_preserves_drc
     (Proofs.boxGauge_sq c i.castSucc j) (Proofs.boxGauge_sq c i.succ j)
     (Proofs.boxGauge_horiz c i j),
   fun i j _ _ => Proofs.gauge_eliminates_frustration_and_preserves_drc
     (Proofs.boxGauge_sq c i j.castSucc) (Proofs.boxGauge_sq c i j.succ)
     (Proofs.boxGauge_vert c i j),
   fun β w => ⟨Proofs.isingPartition_boxGauge c β w, fun A => Proofs.isingExpect_boxGauge c β w A⟩,
   fun β w h => ⟨Proofs.isingPartition_boxGauge_field c β w h,
     fun F => Proofs.isingExpect_boxGauge_pushforward c β w h F,
     fun A => Proofs.isingExpect_boxGauge_field c β w h A,
     fun ω i j => Proofs.unfrustratedEdgeAgreeH_boxGaugeFlip c ω i j,
     fun ω i j => Proofs.unfrustratedEdgeAgreeV_boxGaugeFlip c ω i j⟩⟩

/-- **Remark 5.2 (`dua:mixrem`, Cross-ratio monotonicity, finite- & infinite-volume Griffiths II,
and Kramers–Wannier duality).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Establishes: (1) `(1 + x)/(1 - x)` is monotone in `x < 1`;
(2) finite-volume Griffiths II coupling/field monotonicity;
(3) exact Kramers–Wannier identity `sinh(2β) sinh(2β*) = 1`;
(4) infinite-volume `LatticeGibbs` Griffiths II monomial and two-point monotonicity
    (`External/FoundationA/State.lean`). -/
theorem remark_5_2 :
    (∀ x y : ℝ, x ≤ y → y < 1 → (1 + x) / (1 - x) ≤ (1 + y) / (1 - y)) ∧
    (∀ (n : ℕ) (β : ℝ) (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ) (h₁ h₂ : Fin n → ℝ) (A : Finset (Fin n)),
      0 ≤ β → IsFerromagnetic J₁ → (∀ i j, i ≠ j → J₁ i j ≤ J₂ i j) →
      (∀ x, 0 ≤ h₁ x) → (∀ x, h₁ x ≤ h₂ x) →
      isingExpect β J₁ h₁ (isingSpinProd A) ≤ isingExpect β J₂ h₂ (isingSpinProd A)) ∧
    (∀ β : ℝ, 0 < β → Real.sinh (2 * β) * Real.sinh (2 * betaStar β) = 1) ∧
    (∀ (S : Type) [DecidableEq S] (J K : S → S → ℝ) (h k : S → ℝ) (b : Boundary),
      Ferro J → Ferro K → (∀ x y, J x y ≤ K x y) →
      (∀ x, 0 ≤ h x) → (∀ x, h x ≤ k x) →
      (∀ A : Finset S, LatticeGibbs.state J b h (monomial A) ≤ LatticeGibbs.state K b k (monomial A)) ∧
      (∀ x y : S, LatticeGibbs.state J b h (fun σ => coord x σ * coord y σ) ≤
        LatticeGibbs.state K b k (fun σ => coord x σ * coord y σ))) :=
  ⟨fun _ _ hxy hy => Proofs.cross_ratio_mono hxy hy,
   fun _ _ _ _ _ _ A hβ hJ₁ hJle hh₁ hhle =>
     isingExpect_isingSpinProd_mono hβ hJ₁ hJle hh₁ hhle A,
   fun _ hβ => sinh_mul_sinh_betaStar hβ,
   fun _ _ _ _ _ _ b hJ hK hJK hh hk =>
     ⟨fun A => state_monomial_mono hJ hK hJK hh hk b A,
      fun x y => griffiths_twoPt_mono hJ hK hJK hh hk b x y⟩⟩

/-- **Theorem 5.3 (`dua:box`, Uniform box-to-box dual DRC decay).**
Under `inp : DualDecayBridge` (published `KST23`, `Lebowitz`, `WMTB`, `PartFour` Thm 5.1 & Lem 5.4
inputs plus the finite-volume FKG/symmetry bridge), proves the uniform exponential decay bound
`pDRC R r₀ ≤ C exp(-κ_R r₀)` for all `R ≥ R₀` and `r₀ ≥ 10`. -/
theorem theorem_5_3 (inp : DualDecayBridge) :
    ∃ C > 0, ∀ R r₀ : ℝ, inp.R0 ≤ R → 10 ≤ r₀ →
      inp.pDRC R r₀ ≤ C * Real.exp (-(kappaR R * r₀)) := by
  let C : ℝ := max 1 (16 * inp.C2 / (inp.p_long ^ 8 * inp.c3))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R r₀ hR hr0 => ?_⟩
  obtain ⟨p_pp, p_circ, p_arm, hpp_nn, hdrc_le, hcirc, harm_nn, harm_sq, hfive⟩ :=
    inp.drc_inputs R r₀ hR hr0
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans inp.hR0 hR)
  have h1 := Proofs.dual_drc_box_decay_seven_steps hpp_nn inp.hp_long inp.hc3 inp.hC2 hRpos
    hdrc_le hcirc harm_nn harm_sq hfive
  exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Remark 5.4 (`dua:fkrem`, Uniform box-to-box decay for subcritical dual FK-Ising).**
Under `inp : DualDecayBridge`, proves the identical uniform exponential decay bound
`pFK R r₀ ≤ C exp(-κ_R r₀)` for all `R ≥ R₀` and `r₀ ≥ 10` via Steps 3–7. -/
theorem remark_5_4 (inp : DualDecayBridge) :
    ∃ C > 0, ∀ R r₀ : ℝ, inp.R0 ≤ R → 10 ≤ r₀ →
      inp.pFK R r₀ ≤ C * Real.exp (-(kappaR R * r₀)) := by
  let C : ℝ := max 1 (4 * inp.C2 / (inp.p_long ^ 8 * inp.c3))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R r₀ hR hr0 => ?_⟩
  obtain ⟨p_circ, p_arm, hfk_nn, hcirc, harm_nn, harm_sq, hfive⟩ :=
    inp.fk_inputs R r₀ hR hr0
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans inp.hR0 hR)
  have h1 := Proofs.dual_fk_box_decay_five_steps hfk_nn inp.hp_long inp.hc3 inp.hC2 hRpos
    hcirc harm_nn harm_sq hfive
  exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! ## Section 6: Small-Pocket GHS Bound, Family 1 Elimination, and Main Theorem 1.1 -/

/-- **Lemma 6.1 (`dec:ghs`, Global finite- & infinite-volume GHS small-pocket area bound core).**
UNCONDITIONAL (zero input structures, zero custom axioms).
Proves: (1) finite-volume GHS concavity bound `⟨σ_v⟩_{β,J,r} ≤ β r ∑_w Cov_{β,J,0}(σ_v, σ_w)`;
(2) differential-inequality exponential area bound `exp(2 g(h)) ≤ exp(-2 a h)`;
(3) exact scaling exponent identity converting `R^{-1/8} · u R^{-15/8}` to `M₀ u / (2 R²)`;
(4) infinite-volume `LatticeGibbs` GHS magnetization increment bound (`External/FoundationA/State.lean`). -/
theorem lemma_6_1 :
    (∀ (n : ℕ) (β : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (v : Fin n),
      0 ≤ β → IsFerromagnetic J → 0 ≤ r →
      isingExpect β J (fun _ => r) (isingSpinProd {v}) ≤
        β * r * ∑ w : Fin n, isingSpinCov β J 0 {v} {w}) ∧
    (∀ (g : ℝ → ℝ) (h a : ℝ), 0 ≤ h → g 0 = 0 →
      (∀ r ∈ Set.Icc (0 : ℝ) h, ∃ g' : ℝ, HasDerivAt g g' r ∧ g' ≤ -a) →
      Real.exp (2 * g h) ≤ Real.exp (-2 * a * h)) ∧
    (∀ M0v u R S_card : ℝ, 0 < R → 0 ≤ M0v → 0 ≤ u → 0 ≤ S_card →
      Real.exp (-2 * ((1 / 2 : ℝ) * M0v * R ^ (-(1 / 8 : ℝ)) * S_card) *
        (u * R ^ (-(15 / 8 : ℝ)))) ≤ Real.exp (-(M0v * u / (2 * R ^ 2)) * S_card)) ∧
    (∀ (S : Type) [DecidableEq S] (J : S → S → ℝ) (h : S → ℝ) (x : S) (t : ℝ),
      Ferro J → (∀ v, 0 ≤ h v) → 0 ≤ t →
      Summable (fun y => LatticeGibbs.cov (LatticeGibbs.state J .plus h) (coord x) (coord y)) →
      0 ≤ LatticeGibbs.state J .plus (fun v => h v + t) (coord x) -
            LatticeGibbs.state J .plus h (coord x) ∧
      LatticeGibbs.state J .plus (fun v => h v + t) (coord x) -
            LatticeGibbs.state J .plus h (coord x) ≤
        t * ∑' y, LatticeGibbs.cov (LatticeGibbs.state J .plus h) (coord x) (coord y)) :=
  ⟨fun _ _ _ _ v hβ hJ hr => Proofs.pocket_magnetization_le_ghs hβ hJ hr v,
   fun _ _ _ hh hg0 hd => Proofs.small_pocket_area_bound_of_deriv hh hg0 hd,
   fun _ _ _ _ hR hM0 hu hS => Proofs.small_pocket_exponent_eq hR hM0 hu hS,
   fun _ _ _ _ x _ hJ hh ht hs => ghs_mag_deriv_bound hJ hh x ht hs⟩

/-- **Proposition 6.2 (`dec:fam1`, Exponential elimination of Family 1).**
Under `inp : DecompositionBridge` (published `Aizenman82`/`ADCS`, `GHS`, `GriffithsII`,
`WMTB`, `PartN` inputs plus the Subcase 1a/1b cluster decomposition interface), combines
Klarner's 8-connected animal bound and the Subcase 1a/1b negative-power exponents to prove
`Σ₁(Λ, R, t) ≤ C exp(-100 μ t)` for all sufficiently small `u`, large `N`, and large `R`. -/
theorem proposition_6_2 (inp : DecompositionBridge) :
    (∀ M : ℕ, (Proofs.rootedEightAnimals M).card ≤ 64 ^ M) ∧
    (∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∃ N₁ : ℕ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ (N : ℕ) (R : ℝ), N₁ ≤ N → R₀ ≤ R →
          inp.sigma1 u R ((N : ℝ) * slabHeight u) ≤
            inp.C_fam1 * Real.exp (-(100 * mu * ((N : ℝ) * slabHeight u)))) := by
  refine ⟨Proofs.card_rootedEightAnimals_le, ?_⟩
  obtain ⟨u₁, hu₁, c₂, hc₂, hsub⟩ := inp.fam1_subcase_bound
  have hM0 : 0 < M0 := by unfold M0; positivity
  have hκ : 0 < kappa := by unfold kappa; norm_num
  have hmu : 0 < mu := by unfold mu kappa; norm_num
  have hlim1 : Tendsto (fun u : ℝ => M0 / 2000 * u ^ (-(5 / 24 : ℝ))) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun y : ℝ => y ^ (5 / 24 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hcomp : Tendsto (fun u : ℝ => u ^ (-(5 / 24 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
      refine (hrpow.comp hinv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      change (u⁻¹) ^ (5 / 24 : ℝ) = u ^ (-(5 / 24 : ℝ))
      rw [Real.inv_rpow (le_of_lt hu), ← Real.rpow_neg (le_of_lt hu)]
    exact hcomp.const_mul_atTop (by positivity)
  have hlim2 : Tendsto (fun u : ℝ => (c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ))) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun y : ℝ => y ^ (1 / 24 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hcomp : Tendsto (fun u : ℝ => u ^ (-(1 / 24 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
      refine (hrpow.comp hinv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      change (u⁻¹) ^ (1 / 24 : ℝ) = u ^ (-(1 / 24 : ℝ))
      rw [Real.inv_rpow (le_of_lt hu), ← Real.rpow_neg (le_of_lt hu)]
    exact hcomp.const_mul_atTop (by positivity)
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      100 * mu ≤ M0 / 2000 * u ^ (-(5 / 24 : ℝ)) ∧
      100 * mu ≤ (c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ)) :=
    (hlim1.eventually_ge_atTop (100 * mu)).and (hlim2.eventually_ge_atTop (100 * mu))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let u₀ : ℝ := min u₁ (δ / 2)
  have hu₀ : 0 < u₀ := lt_min hu₁ (half_pos hδ)
  refine ⟨u₀, hu₀, fun u hu0 hu_le => ?_⟩
  have hu_u1 : u ≤ u₁ := le_trans hu_le (min_le_left _ _)
  have hmem : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact lt_of_le_of_lt (le_trans hu_le (min_le_right _ _)) (half_lt_self hδ)
  obtain ⟨hb1, hb2⟩ := hball hmem hu0
  obtain ⟨N₁, R₀, hR₀, hbound⟩ := hsub u hu0 hu_u1
  refine ⟨N₁, R₀, hR₀, fun N R hN hR => ?_⟩
  set t : ℝ := (N : ℝ) * slabHeight u
  have ht_nn : 0 ≤ t := by
    dsimp only [t, slabHeight]
    exact mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hu0.le _)
  have h1 := hbound N R hN hR
  have he1 : Real.exp (-(M0 / 2000 * u ^ (-(5 / 24 : ℝ)) * t)) ≤ Real.exp (-(100 * mu * t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-((c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ)) * t)) ≤
      Real.exp (-(100 * mu * t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hCf : 0 ≤ inp.C_fam1 / 2 := by linarith [inp.hC_fam1]
  have hsum : (inp.C_fam1 / 2) * Real.exp (-(M0 / 2000 * u ^ (-(5 / 24 : ℝ)) * t)) +
      (inp.C_fam1 / 2) * Real.exp (-((c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ)) * t)) ≤
      inp.C_fam1 * Real.exp (-(100 * mu * t)) := by
    calc (inp.C_fam1 / 2) * Real.exp (-(M0 / 2000 * u ^ (-(5 / 24 : ℝ)) * t)) +
          (inp.C_fam1 / 2) * Real.exp (-((c₂ / 200) * kappa * u ^ (-(1 / 24 : ℝ)) * t))
        ≤ (inp.C_fam1 / 2) * Real.exp (-(100 * mu * t)) +
          (inp.C_fam1 / 2) * Real.exp (-(100 * mu * t)) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 hCf) (mul_le_mul_of_nonneg_left he2 hCf)
      _ = inp.C_fam1 * Real.exp (-(100 * mu * t)) := by ring
  exact le_trans h1 hsum

/-! ## Section 1: Main Theorem 1.1 -/

/-- **Theorem 1.1 (`thm:P1`, Sharp McCoy–Wu Airy asymptotics for `m(u)`).**
Under `inp : PublishedScalingInputs` (published `CGN`, `FKG`, `PartFour`, `PartN`, `WMTB`,
`DCHN`, `DCGP`, `KST23`, `BalianBrezin`, `NewmanGauss`, `Aizenman82`/`ADCS` inputs plus the
explicitly documented finite-to-infinite interface bridges in `Defs/Core.lean`), assembles
Theorem 2.1, Proposition 3.1, Proposition 4.2, Proposition 6.2, Klarner's 8-connected animal
bound (`card_rootedEightAnimals_le`), Table 1 exponent margins (`family_assembly_exp_decay`),
and the grid-to-continuum upgrade (`continuous_time_exp_decay_of_grid`) to prove:
1. For every `ε > 0`, eventually as `u → 0⁺`, `(m(u) - μ) / u^{2/3} ≥ λ₁ - ε`;
2. `liminf_{u → 0⁺} (m(u) - μ) / u^{2/3} ≥ λ₁` (eq. `int:lb`);
3. Combining with `PartN` Theorem 1.1 (`inp.m_upper`),
   `(m(u) - μ) / u^{2/3} → λ₁` as `u → 0⁺` (eq. `int:exact`). -/
theorem theorem_1_1 (inp : PublishedScalingInputs) :
    (∀ ε > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), lambda1 - ε ≤ (inp.m u - mu) / u ^ (2 / 3 : ℝ)) ∧
    (lambda1 ≤ Filter.liminf (fun u => (inp.m u - mu) / u ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ))) ∧
    Tendsto (fun u => (inp.m u - mu) / u ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 lambda1) := by
  have hquant : ∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ) ≤ inp.m u := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨_, C', hC'_pos, hpin⟩ := proposition_3_1 inp.pin
    obtain ⟨_, htube⟩ := proposition_4_2 inp.strip inp.tube
    obtain ⟨u_tub, hu_tub, htub_bd⟩ := htube (ε / 2) hε2
    obtain ⟨_, u_fam, hu_fam, hfam_bd⟩ := proposition_6_2 inp.decomp
    let C1 : ℝ := 2 * Real.log 64 + 2 * C'
    let C2 : ℝ := 6 * C'
    have hC1 : 0 ≤ C1 := by
      have : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
      linarith
    have hC2 : 0 ≤ C2 := by linarith
    obtain ⟨u_asm, hu_asm, hasm⟩ := Proofs.family_assembly_exp_decay hC1 hC2
      inp.tube.hC_tub inp.decomp.hC_fam1 (ε / 2) hε2
    -- Also ensure `u ≤ min(e^{-1}, e^{-2 c_pin})`, `u * (log(1/u))² ≤ 1` (not even needed if folded
    -- into `C2`), and `u ≤ 1` and `u^{2/3}` small enough that `mu + (lambda1 - ε) u^{2/3} ≥ 0`.
    have hlog_van : Tendsto (fun u : ℝ => u * Real.log (1 / u)) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_rpow_mul_log_inv_div_two_thirds (α := 1) (by norm_num)
      have hmul : Tendsto (fun u : ℝ =>
          (u ^ (1 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) * u ^ (2 / 3 : ℝ))
          (𝓝[>] 0) (𝓝 (0 * 0)) :=
        h.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0
          |>.mono_left nhdsWithin_le_nhds |>.trans (by rw [Real.zero_rpow (by norm_num)]))
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hpos : u ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
      rw [div_mul_cancel₀ _ hpos, Real.rpow_one]
    have h_u_log_le : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        u * Real.log (1 / u) ≤ u ^ (-(1 / 12 : ℝ)) ∧
        u ^ (1 / 12 : ℝ) * Real.log (1 / u) ≤ 1 := by
      have h1 : Tendsto (fun u : ℝ => u ^ (1 / 12 : ℝ) * Real.log (1 / u)) (𝓝[>] 0) (𝓝 0) := by
        have h := tendsto_rpow_mul_log_inv_div_two_thirds (α := 3 / 4) (by norm_num)
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hsub : u ^ (3 / 4 : ℝ) / u ^ (2 / 3 : ℝ) = u ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_sub hu]; norm_num
        rw [mul_div_right_comm, hsub]
      filter_upwards [h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u h1u hu0 hu1
      refine ⟨?_, le_of_lt h1u⟩
      have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg (one_le_div hu0 |>.mpr hu1.2.le)
      have hp : u ^ (1 / 12 : ℝ) * Real.log (1 / u) ≤ 1 := le_of_lt h1u
      have hle1 : u ≤ u ^ (-(1 / 12 : ℝ)) * u ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num; exact hu1.2.le
      calc u * Real.log (1 / u)
          ≤ (u ^ (-(1 / 12 : ℝ)) * u ^ (1 / 12 : ℝ)) * Real.log (1 / u) :=
            mul_le_mul_of_nonneg_right hle1 hlog_nn
        _ = u ^ (-(1 / 12 : ℝ)) * (u ^ (1 / 12 : ℝ) * Real.log (1 / u)) := by ring
        _ ≤ u ^ (-(1 / 12 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hu0.le _)
        _ = u ^ (-(1 / 12 : ℝ)) := mul_one _
    -- Also keep `mu + (lambda1 - ε) * u^(2/3) ≥ 0`
    have hnu_nn_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ) := by
      have ht : Tendsto (fun u : ℝ => mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 mu) := by
        have h0 : Tendsto (fun u : ℝ => u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0
            |>.mono_left nhdsWithin_le_nhds).trans (by rw [Real.zero_rpow (by norm_num)])
        simpa using tendsto_const_nhds.add (h0.const_mul (lambda1 - ε))
      exact ht.eventually (Ici_mem_nhds (by unfold mu kappa; norm_num))
    have hcomb := h_u_log_le.and hnu_nn_ev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
    obtain ⟨δ, hδ, hball⟩ := hcomb
    let u₀ : ℝ := min (min u_tub u_fam)
      (min (min u_asm (δ / 2)) (min (Real.exp (-1)) (Real.exp (-(2 * inp.pin.c_pin)))))
    have hu₀ : 0 < u₀ := by
      have : 0 < Real.exp (-1) := Real.exp_pos _
      have : 0 < Real.exp (-(2 * inp.pin.c_pin)) := Real.exp_pos _
      have : 0 < δ / 2 := half_pos hδ
      exact lt_min (lt_min hu_tub hu_fam) (lt_min (lt_min hu_asm this) (lt_min (Real.exp_pos _) (Real.exp_pos _)))
    refine ⟨u₀, hu₀, fun u hu0 hu_le => ?_⟩
    have hu_tub' : u ≤ u_tub := le_trans hu_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hu_fam' : u ≤ u_fam := le_trans hu_le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hu_asm' : u ≤ u_asm := le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hu_δ : u ≤ δ / 2 := le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hu_pin : u ≤ min (Real.exp (-1)) (Real.exp (-(2 * inp.pin.c_pin))) :=
      le_trans hu_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hu_e : u ≤ Real.exp (-1) := le_trans hu_pin (min_le_left _ _)
    have hu_1 : u ≤ 1 := le_trans hu_e (Real.exp_lt_one_iff.mpr (by norm_num)).le
    have hmem : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      exact lt_of_le_of_lt hu_δ (half_lt_self hδ)
    obtain ⟨⟨_, hlog_small⟩, hnu_nn⟩ := hball hmem hu0
    obtain ⟨Cu, R_tub, hCu_nn, hR_tub, htube_u⟩ := htub_bd u hu0 hu_tub'
    obtain ⟨N₁, R_fam, hR_fam, hfam_u⟩ := hfam_bd u hu0 hu_fam'
    set ν : ℝ := mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)
    -- Apply grid-to-continuous-time decay on `t = N * slabHeight u` (`T₀ = u^{-7/6}`) for `N ≥ max 4 N₁`
    have hgrid : ∀ N : ℕ, max 4 N₁ ≤ N →
        inp.covCont u ((N : ℝ) * slabHeight u) ≤
          (Cu + inp.decomp.C_fam1) * Real.exp (-ν * ((N : ℝ) * slabHeight u)) := by
      intro N hN
      have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
      set t : ℝ := (N : ℝ) * slabHeight u
      have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hu0.le _)
      set B_tube : ℝ := Cu * Real.exp (-(mu + (lambda1 - ε / 2) * u ^ (2 / 3 : ℝ)) * t +
        inp.tube.C_tub * u ^ (17 / 24 : ℝ) * t)
      set B_fam1 : ℝ := inp.decomp.C_fam1 * Real.exp (-(100 * mu * t))
      have hB_tube_nn : 0 ≤ B_tube := mul_nonneg hCu_nn (Real.exp_pos _).le
      have hdecomp := inp.covCont_grid_decomp u hu0 hu_1 N hN4 B_tube B_fam1 (by
        filter_upwards [eventually_ge_atTop (max R_tub R_fam)] with R hR
        refine ⟨fun M hM => ?_, hfam_u N R hN1 (le_trans (le_max_right _ _) hR)⟩
        have ht0 := htube_u N M R hN4 hM (le_trans (le_max_left _ _) hR)
        have hneg : -(mu + (lambda1 - ε / 2) * u ^ (2 / 3 : ℝ)) * t =
            -((mu + (lambda1 - ε / 2) * u ^ (2 / 3 : ℝ)) * t) := by ring
        dsimp only [B_tube, t] at ⊢ hneg
        rw [hneg]; exact ht0)
      -- Bound the Family-2 prefactor sum `∑_{M ≤ floor(u^{13/12} t)} 64^M * pinRatioSq`
      have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg (one_le_div hu0 |>.mpr hu_1)
      have hK_bound : ∀ M : ℕ, M < Nat.floor (animalThreshold u t) + 1 →
          ((Proofs.rootedEightAnimals M).card : ℝ) *
            inp.pin.pinRatioSq u (4 * (M : ℝ)) (8 * (M : ℝ))
              (3 * (M : ℝ) * (slabHeight u + tileWidth u)) (wallPadding inp.pin.c_pin u) ≤
            (64 * Real.exp (C' + C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
              C' * u * (Real.log (1 / u)) ^ 2)) ^ M := by
        intro M _
        have hcard : ((Proofs.rootedEightAnimals M).card : ℝ) ≤ (64 : ℝ) ^ M := by
          exact_mod_cast Proofs.card_rootedEightAnimals_le M
        have hT0L0 : 0 ≤ slabHeight u + tileWidth u := by
          unfold slabHeight tileWidth
          exact add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)
        have hpinM := hpin u (M : ℝ) (4 * (M : ℝ)) (8 * (M : ℝ))
          (3 * (M : ℝ) * (slabHeight u + tileWidth u)) (slabHeight u) (tileWidth u)
          hu0 hu_pin (Nat.cast_nonneg M) hT0L0 (by positivity) le_rfl (by positivity) le_rfl (by positivity) le_rfl
        have hpin_rew : inp.pin.pinRatioSq u (4 * (M : ℝ)) (8 * (M : ℝ))
            (3 * (M : ℝ) * (slabHeight u + tileWidth u)) (wallPadding inp.pin.c_pin u) ≤
            (Real.exp (C' + C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
              C' * u * (Real.log (1 / u)) ^ 2)) ^ M := by
          rw [← Real.exp_natCast_mul]
          refine le_trans hpinM (le_of_eq (congrArg Real.exp (by ring)))
        have hpin_nn : 0 ≤ (Real.exp (C' + C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
            C' * u * (Real.log (1 / u)) ^ 2)) ^ M := by positivity
        calc ((Proofs.rootedEightAnimals M).card : ℝ) *
              inp.pin.pinRatioSq u (4 * (M : ℝ)) (8 * (M : ℝ))
                (3 * (M : ℝ) * (slabHeight u + tileWidth u)) (wallPadding inp.pin.c_pin u)
            ≤ ((Proofs.rootedEightAnimals M).card : ℝ) *
              (Real.exp (C' + C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
                C' * u * (Real.log (1 / u)) ^ 2)) ^ M :=
              mul_le_mul_of_nonneg_left hpin_rew (Nat.cast_nonneg _)
          _ ≤ (64 : ℝ) ^ M *
              (Real.exp (C' + C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
                C' * u * (Real.log (1 / u)) ^ 2)) ^ M :=
              mul_le_mul_of_nonneg_right hcard hpin_nn
          _ = _ := (mul_pow _ _ _).symm
      set base : ℝ := 64 * Real.exp (C' + C' * u * Real.log (1 / u) *
        (slabHeight u + tileWidth u) + C' * u * (Real.log (1 / u)) ^ 2)
      have hbase_ge2 : 2 ≤ base := by
        have hexp_ge1 : 1 ≤ Real.exp (C' + C' * u * Real.log (1 / u) *
            (slabHeight u + tileWidth u) + C' * u * (Real.log (1 / u)) ^ 2) := by
          rw [Real.one_le_exp_iff]
          have hT0L0 : 0 ≤ slabHeight u + tileWidth u := by
            unfold slabHeight tileWidth
            exact add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)
          positivity
        linarith
      have hsum_geom :
          ∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) *
              inp.pin.pinRatioSq u (4 * (M : ℝ)) (8 * (M : ℝ))
                (3 * (M : ℝ) * (slabHeight u + tileWidth u)) (wallPadding inp.pin.c_pin u) ≤
            base ^ (Nat.floor (animalThreshold u t) + 1) := by
        calc ∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1), _
            ≤ ∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1), base ^ M :=
              Finset.sum_le_sum fun M hM => hK_bound M (Finset.mem_range.mp hM)
          _ ≤ base ^ (Nat.floor (animalThreshold u t) + 1) :=
              Proofs.geom_sum_animals_le hbase_ge2 _
      -- Notice `animalThreshold u t = u^{13/12} * (N * u^{-7/6}) = N * u^{-1/12} ≥ 4`!
      have hAT_ge1 : 1 ≤ animalThreshold u t := by
        dsimp only [t, animalThreshold, slabHeight]
        have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        have h1 : u ^ (13 / 12 : ℝ) * ((N : ℝ) * u ^ (-(7 / 6 : ℝ))) =
            (N : ℝ) * u ^ (-(1 / 12 : ℝ)) := by
          have hp : u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ)) = u ^ (-(1 / 12 : ℝ)) := by
            rw [← Real.rpow_add hu0]; norm_num
          calc u ^ (13 / 12 : ℝ) * ((N : ℝ) * u ^ (-(7 / 6 : ℝ)))
              = (N : ℝ) * (u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ))) := by ring
            _ = (N : ℝ) * u ^ (-(1 / 12 : ℝ)) := by rw [hp]
        rw [h1]
        have hupow : (1 : ℝ) ≤ u ^ (-(1 / 12 : ℝ)) := by
          rw [Real.rpow_neg hu0.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hu0 _)).mpr
            (Real.rpow_le_one hu0.le hu_1 (by norm_num))
        nlinarith
      have hK_le_2AT : ((Nat.floor (animalThreshold u t) + 1 : ℕ) : ℝ) ≤ 2 * animalThreshold u t := by
        have hf : (Nat.floor (animalThreshold u t) : ℝ) ≤ animalThreshold u t :=
          Nat.floor_le (by linarith)
        push_cast; linarith
      have hbase_eq : base = Real.exp (Real.log 64 + C' +
          C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
          C' * u * (Real.log (1 / u)) ^ 2) := by
        dsimp only [base]
        calc (64 : ℝ) * Real.exp (C' + C' * u * Real.log (1 / u) *
              (slabHeight u + tileWidth u) + C' * u * (Real.log (1 / u)) ^ 2)
            = Real.exp (Real.log 64) * Real.exp (C' + C' * u * Real.log (1 / u) *
              (slabHeight u + tileWidth u) + C' * u * (Real.log (1 / u)) ^ 2) := by
              rw [Real.exp_log (by norm_num)]
          _ = Real.exp (Real.log 64 + C' +
              C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
              C' * u * (Real.log (1 / u)) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
      have hbase_pow : base ^ (Nat.floor (animalThreshold u t) + 1) ≤
          Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) *
            Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) := by
        rw [hbase_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlen := wall_pinning_length_bound hu0 hu_1 ht_nn
        have hAT_nn : 0 ≤ animalThreshold u t := by linarith
        have hSL_nn : 0 ≤ slabHeight u + tileWidth u := by
          unfold slabHeight tileWidth
          exact add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)
        have harg_nn : 0 ≤ Real.log 64 + C' +
            C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
            C' * u * (Real.log (1 / u)) ^ 2 := by
          have : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
          positivity
        have hstep1 : ((Nat.floor (animalThreshold u t) + 1 : ℕ) : ℝ) *
            (Real.log 64 + C' +
              C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
              C' * u * (Real.log (1 / u)) ^ 2) ≤
            (2 * animalThreshold u t) *
              (Real.log 64 + C' +
                C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
                C' * u * (Real.log (1 / u)) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_le_2AT harg_nn
        have hsq_log : u * (Real.log (1 / u)) ^ 2 * animalThreshold u t ≤
            u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t := by
          dsimp only [animalThreshold]
          have hp : u * u ^ (13 / 12 : ℝ) = u ^ (25 / 12 : ℝ) := by
            calc u * u ^ (13 / 12 : ℝ)
                = u ^ (1 : ℝ) * u ^ (13 / 12 : ℝ) := by rw [Real.rpow_one]
              _ = u ^ ((1 : ℝ) + 13 / 12) := (Real.rpow_add hu0 _ _).symm
              _ = u ^ (25 / 12 : ℝ) := by norm_num
          have hp2 : u ^ (11 / 12 : ℝ) * u ^ (1 / 12 : ℝ) = u := by
            calc u ^ (11 / 12 : ℝ) * u ^ (1 / 12 : ℝ)
                = u ^ ((11 / 12 : ℝ) + 1 / 12) := (Real.rpow_add hu0 _ _).symm
              _ = u ^ (1 : ℝ) := by norm_num
              _ = u := Real.rpow_one u
          have hle_u : u ^ (25 / 12 : ℝ) ≤ u ^ (11 / 12 : ℝ) * u ^ (1 / 12 : ℝ) := by
            rw [hp2]
            calc u ^ (25 / 12 : ℝ) ≤ u ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hu0 hu_1 (by norm_num)
              _ = u := Real.rpow_one u
          calc u * (Real.log (1 / u)) ^ 2 * (u ^ (13 / 12 : ℝ) * t)
              = (u * u ^ (13 / 12 : ℝ)) * (Real.log (1 / u)) ^ 2 * t := by ring
            _ = u ^ (25 / 12 : ℝ) * (Real.log (1 / u)) ^ 2 * t := by rw [hp]
            _ ≤ (u ^ (11 / 12 : ℝ) * u ^ (1 / 12 : ℝ)) * (Real.log (1 / u)) ^ 2 * t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_u (sq_nonneg _)) ht_nn
            _ = u ^ (11 / 12 : ℝ) * (u ^ (1 / 12 : ℝ) * Real.log (1 / u)) * Real.log (1 / u) * t := by ring
            _ ≤ u ^ (11 / 12 : ℝ) * 1 * Real.log (1 / u) * t := by
                have h1 : u ^ (11 / 12 : ℝ) * (u ^ (1 / 12 : ℝ) * Real.log (1 / u)) ≤
                    u ^ (11 / 12 : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hlog_small (Real.rpow_nonneg hu0.le (11 / 12 : ℝ))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlog_nn) ht_nn
            _ = u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t := by ring
        have hlen_u : u * Real.log (1 / u) * (animalThreshold u t * (slabHeight u + tileWidth u)) ≤
            2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t := by
          have hp : u * u ^ (-(1 / 12 : ℝ)) = u ^ (11 / 12 : ℝ) := by
            calc u * u ^ (-(1 / 12 : ℝ))
                = u ^ (1 : ℝ) * u ^ (-(1 / 12 : ℝ)) := by rw [Real.rpow_one]
              _ = u ^ ((1 : ℝ) + -(1 / 12 : ℝ)) := (Real.rpow_add hu0 _ _).symm
              _ = u ^ (11 / 12 : ℝ) := by norm_num
          calc u * Real.log (1 / u) * (animalThreshold u t * (slabHeight u + tileWidth u))
              ≤ u * Real.log (1 / u) * (2 * u ^ (-(1 / 12 : ℝ)) * t) :=
                mul_le_mul_of_nonneg_left hlen (mul_nonneg hu0.le hlog_nn)
            _ = 2 * (u * u ^ (-(1 / 12 : ℝ))) * Real.log (1 / u) * t := by ring
            _ = 2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t := by rw [hp]
        have hbound_final :
            (2 * animalThreshold u t) *
              (Real.log 64 + C' +
                C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
                C' * u * (Real.log (1 / u)) ^ 2) ≤
            C1 * u ^ (13 / 12 : ℝ) * t + C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t := by
          have hexp_lhs :
              (2 * animalThreshold u t) *
                (Real.log 64 + C' +
                  C' * u * Real.log (1 / u) * (slabHeight u + tileWidth u) +
                  C' * u * (Real.log (1 / u)) ^ 2) =
              (2 * Real.log 64 + 2 * C') * (u ^ (13 / 12 : ℝ) * t) +
              (2 * C') * (u * Real.log (1 / u) * (animalThreshold u t * (slabHeight u + tileWidth u))) +
              (2 * C') * (u * (Real.log (1 / u)) ^ 2 * animalThreshold u t) := by
            dsimp only [animalThreshold]
            ring
          rw [hexp_lhs]
          dsimp only [C1, C2]
          nlinarith [hC'_pos]
        exact le_trans hstep1 hbound_final
      have h2 : inp.covCont u t ≤
          Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) *
            Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) * B_tube + B_fam1 := by
        calc inp.covCont u t
            ≤ _ * B_tube + B_fam1 := hdecomp
          _ ≤ base ^ (Nat.floor (animalThreshold u t) + 1) * B_tube + B_fam1 :=
              add_le_add (mul_le_mul_of_nonneg_right hsum_geom hB_tube_nn) le_rfl
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hbase_pow hB_tube_nn) le_rfl
      have h3 := hasm u hu0 hu_asm' t ht_nn Cu hCu_nn
      have h2e : 2 * (ε / 2) = ε := by ring
      rw [h2e] at h3
      exact le_trans h2 h3
    have hT0_pos : 0 < slabHeight u := Real.rpow_pos_of_pos hu0 _
    obtain ⟨C_cont, hC_cont_nn, hcont_bd⟩ :=
      Proofs.continuous_time_exp_decay_of_grid hT0_pos hnu_nn
        (add_nonneg hCu_nn inp.decomp.hC_fam1) (inp.covCont_0_nonneg u hu0)
        (inp.covCont_anti u hu0) le_rfl hgrid
    exact inp.massGap_ge_of_exp_decay u hu0 ν hnu_nn ⟨C_cont, hC_cont_nn, hcont_bd⟩
  have h1 := Proofs.theorem_1_1_lower_bound_of_eps hquant
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun u => (inp.m u - mu) / u ^ (2 / 3 : ℝ)) := by
    refine ⟨lambda1 + 1, ?_⟩
    exact inp.m_upper 1 zero_lt_one
  exact ⟨h1.1, h1.2 hbdd, Proofs.theorem_1_1_exact_asymptotic h1.1 inp.m_upper⟩

end IsingAiryLowerBound.Paper
