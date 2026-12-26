-- Adapted from google-deepmind/formal-papers (Apache-2.0): module import paths remapped for IsingAiryLowerBound.
module

public import IsingAiryLowerBound.External.LatticeCorrelation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv

/-!
# Ferromagnetic Ising Models, Hubbard–Stratonovich Linearization, and Nishimori Identities

Finite-volume Ising spin systems on Boolean configuration spaces `V → Bool`, ferromagnetic
log-supermodularity and FKG/Holley correlation inequalities, zero-field spin-flip symmetry,
log-partition cumulant derivatives and positive-semidefinite susceptibility, the uniform Rademacher
moment generating function and multidimensional Hubbard–Stratonovich Gaussian decoupling identity,
and the Nishimori Bayes-tilt logistic moment identities.

## Main declarations
- `ProbabilityTheory.isingSpin`, `ProbabilityTheory.isingSpinProd`,
  `ProbabilityTheory.IsFerromagnetic`, `ProbabilityTheory.isingHamiltonian`,
  `ProbabilityTheory.isingBoltzmannWeight`, `ProbabilityTheory.isingPartition`,
  `ProbabilityTheory.isingPressure`, `ProbabilityTheory.isingGibbsMeasure`,
  `ProbabilityTheory.isingExpect`, `ProbabilityTheory.isingSpinCov`.
- `ProbabilityTheory.holleyDominates_isingBoltzmannWeight`,
  `ProbabilityTheory.isLogSupermodular_isingBoltzmannWeight`,
  `ProbabilityTheory.isingExpect_mul_ge_of_monotone`,
  `ProbabilityTheory.isingSpinCov_singleton_nonneg`,
  `ProbabilityTheory.isingExpect_mono_field`,
  `ProbabilityTheory.map_flipConfig_isingGibbsMeasure_zero`,
  `ProbabilityTheory.isingExpect_isingSpinProd_zero_eq_zero_of_odd`.
- `ProbabilityTheory.contDiff_isingPressure_line`,
  `ProbabilityTheory.deriv_isingPressure_line_zero`,
  `ProbabilityTheory.deriv_deriv_isingPressure_line_zero`,
  `ProbabilityTheory.deriv_deriv_isingPressure_line_zero_eq_variance`,
  `ProbabilityTheory.posSemidef_isingSpinCov_matrix`,
  `ProbabilityTheory.convexOn_isingPressure`.
- `ProbabilityTheory.integral_exp_sum_isingSpin_bernoulliHomMeasure`,
  `ProbabilityTheory.hubbard_stratonovich_pointwise`,
  `ProbabilityTheory.hubbard_stratonovich_partition`.
- `ProbabilityTheory.logOddsShift`, `ProbabilityTheory.SatisfiesNishimori`,
  `ProbabilityTheory.satisfiesNishimori_iff_rnDeriv`,
  `ProbabilityTheory.satisfiesNishimori_gaussianReal`,
  `ProbabilityTheory.SatisfiesNishimori.integral_exp_neg`,
  `ProbabilityTheory.SatisfiesNishimori.first_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.second_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.centered_first_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.centered_second_moment_sigmoid`.

## References

* H. Akın, *Gibbs measures of an Ising model with competing interactions on the triangular
  chandelier-lattice*, arXiv:1801.00781 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

section IsingDefs

/-- Global spin flip . -/
def flipConfig {V : Type*} (ω : V → Bool) : V → Bool := fun i ↦ !(ω i)

@[simp] theorem flipConfig_apply {V : Type*} (ω : V → Bool) (i : V) :
    flipConfig ω i = !(ω i) := rfl

@[simp] theorem flipConfig_flipConfig {V : Type*} (ω : V → Bool) :
    flipConfig (flipConfig ω) = ω := by
  ext i; simp [flipConfig]

theorem measurable_flipConfig {V : Type*} :
    Measurable (flipConfig (V := V)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_of_countable _).comp (measurable_pi_apply i)


/-- Ising spin encoding $s : \mathrm{Bool} \to \{-1, +1\} \subseteq \mathbb{R}$ sending `true` to
$+1$ and `false` to $-1$. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of the Ising spin encoding `isingSpin`. -/
theorem isingSpin_def (b : Bool) : isingSpin b = if b then 1 else -1 := rfl

/-- The Ising spin of `true` is $+1$. -/
@[simp, grind =] theorem isingSpin_true : isingSpin true = 1 := rfl

/-- The Ising spin of `false` is $-1$. -/
@[simp, grind =] theorem isingSpin_false : isingSpin false = -1 := rfl

/-- Boolean negation flips the sign of `isingSpin`. -/
@[simp, grind =] theorem isingSpin_not (b : Bool) : isingSpin (!b) = -isingSpin b := by
  cases b <;> norm_num

/-- Every Ising spin squares to $1$. -/
@[simp, grind =] theorem isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by cases b <;> norm_num

/-- Every Ising spin has unit absolute value $|s(b)| = 1$. -/
theorem abs_isingSpin (b : Bool) : |isingSpin b| = 1 := by cases b <;> norm_num

/-- The Ising spin map $s : \mathrm{Bool} \to \mathbb{R}$ is monotone nondecreasing. -/
theorem monotone_isingSpin : Monotone isingSpin := fun a b hab ↦ by
  cases a <;> cases b
  · exact le_rfl
  · norm_num
  · exact (not_le_of_gt Bool.false_lt_true hab).elim
  · exact le_rfl

/-- Lattice modularity of the Ising spin map: $s(a \sqcup b) + s(a \sqcap b) = s(a) + s(b)$. -/
theorem isingSpin_sup_add_inf (a b : Bool) :
    isingSpin (a ⊔ b) + isingSpin (a ⊓ b) = isingSpin a + isingSpin b := by
  cases a <;> cases b <;> norm_num

/-- Two-variable supermodularity of products of Ising spins. -/
theorem isingSpin_supermodular (a₁ a₂ b₁ b₂ : Bool) :
    isingSpin a₁ * isingSpin b₁ + isingSpin a₂ * isingSpin b₂ ≤
      isingSpin (a₁ ⊔ a₂) * isingSpin (b₁ ⊔ b₂) + isingSpin (a₁ ⊓ a₂) * isingSpin (b₁ ⊓ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num

/-- Coordinate evaluation of `isingSpin` along a flipped configuration negates the spin. -/
@[grind =] theorem isingSpin_flipConfig {V : Type*} (ω : V → Bool) (i : V) :
    isingSpin (flipConfig ω i) = -isingSpin (ω i) := by simp

/-- Multi-spin observable $\sigma_A(\omega) = \prod_{i \in A} s(\omega_i)$ over $A \subseteq V$. -/
def isingSpinProd {V : Type*} (A : Finset V) (ω : V → Bool) : ℝ := ∏ i ∈ A, isingSpin (ω i)

/-- Definitional unfolding of the multi-spin observable `isingSpinProd`. -/
theorem isingSpinProd_def {V : Type*} (A : Finset V) (ω : V → Bool) :
    isingSpinProd A ω = ∏ i ∈ A, isingSpin (ω i) := rfl

/-- The empty multi-spin product $\sigma_\emptyset(\omega)$ equals $1$. -/
@[simp, grind =] theorem isingSpinProd_empty {V : Type*} (ω : V → Bool) :
    isingSpinProd (∅ : Finset V) ω = 1 := rfl

/-- The singleton multi-spin product $\sigma_{\{i\}}(\omega)$ equals $s(\omega_i)$. -/
@[simp, grind =] theorem isingSpinProd_singleton {V : Type*} (i : V) (ω : V → Bool) :
    isingSpinProd ({i} : Finset V) ω = isingSpin (ω i) := Finset.prod_singleton _ _

/-- Under global spin-flip `flipConfig`, $\sigma_A$ transforms with parity $(-1)^{|A|}$. -/
theorem isingSpinProd_flipConfig {V : Type*} (A : Finset V) (ω : V → Bool) :
    isingSpinProd A (flipConfig ω) = (-1 : ℝ) ^ A.card * isingSpinProd A ω := by
  simp only [isingSpinProd, isingSpin_flipConfig]
  simp_rw [show ∀ i : V, -isingSpin (ω i) = (-1 : ℝ) * isingSpin (ω i) from fun _ ↦ by ring,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- A coupling matrix $J \in \mathbb{R}^{V \times V}$ is ferromagnetic if $J_{i, j} \ge 0$ for all
off-diagonal pairs $i \ne j$. -/
def IsFerromagnetic {V : Type*} (J : Matrix V V ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ J i j

/-- Definitional unfolding of `IsFerromagnetic`. -/
theorem isFerromagnetic_def {V : Type*} (J : Matrix V V ℝ) :
    IsFerromagnetic J = (∀ i j, i ≠ j → 0 ≤ J i j) := rfl

/-- Characterization of `IsFerromagnetic J` by nonnegativity of all off-diagonal couplings. -/
@[simp, grind =] theorem isFerromagnetic_iff {V : Type*} {J : Matrix V V ℝ} :
    IsFerromagnetic J ↔ ∀ i j, i ≠ j → 0 ≤ J i j := Iff.rfl

/-- Nontrivial positive witness for `IsFerromagnetic` on `Fin 2`. -/
theorem exists_nontrivial_isFerromagnetic :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (J : Matrix V V ℝ),
      (∃ i j, i ≠ j ∧ 0 < J i j) ∧ IsFerromagnetic J := by
  refine ⟨Fin 2, inferInstance, inferInstance, Matrix.of (fun _ _ ↦ (1 : ℝ)),
    ⟨0, 1, by decide, ?_⟩, fun _ _ _ ↦ ?_⟩ <;> simp

/-- Nontrivial negative witness for `IsFerromagnetic` on `Fin 2`. -/
theorem exists_nontrivial_not_isFerromagnetic :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (J : Matrix V V ℝ),
      ¬ IsFerromagnetic J := by
  refine ⟨Fin 2, inferInstance, inferInstance, Matrix.of (fun i j ↦ if i = j then 0 else -1), ?_⟩
  intro h; have h01 := h 0 1 (by decide); norm_num at h01

/-- Finite-volume Ising Hamiltonian
$H_{J, h}(\omega) = -\frac{1}{2}\sum_{i, j \in V} J_{i, j} s(\omega_i) s(\omega_j) -
\sum_{i \in V} h_i s(\omega_i)$. -/
noncomputable def isingHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
    ∑ i : V, h i * isingSpin (ω i)

/-- Definitional unfolding of the finite-volume Ising Hamiltonian `isingHamiltonian`. -/
theorem isingHamiltonian_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : isingHamiltonian J h ω =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
        ∑ i : V, h i * isingSpin (ω i) := rfl

/-- Unnormalized Ising Boltzmann weight $w_{\beta, J, h}(\omega) = \exp(-\beta H_{J, h}(\omega))$.
-/
noncomputable def isingBoltzmannWeight {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (ω : V → Bool) : ℝ := Real.exp (-β * isingHamiltonian J h ω)

/-- Definitional unfolding of the Ising Boltzmann weight `isingBoltzmannWeight`. -/
theorem isingBoltzmannWeight_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : isingBoltzmannWeight β J h ω = Real.exp (-β * isingHamiltonian J h ω) := rfl

/-- Every Ising Boltzmann weight is strictly positive. -/
theorem isingBoltzmannWeight_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : 0 < isingBoltzmannWeight β J h ω := Real.exp_pos _

/-- Finite-volume Ising partition function
$Z_V(\beta, J, h) = \sum_{\omega \in \{0, 1\}^V} \exp(-\beta H_{J, h}(\omega))$. -/
noncomputable def isingPartition {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (isingBoltzmannWeight β J h)

/-- Definitional unfolding of the finite-volume Ising partition function `isingPartition`. -/
theorem isingPartition_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition β J h =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (isingBoltzmannWeight β J h) := rfl

/-- Representation of `isingPartition` as an unconditional `tsum` over `V → Bool`. -/
theorem isingPartition_eq_tsum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition β J h = ∑' ω : V → Bool, isingBoltzmannWeight β J h ω := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool); exact (tsum_fintype _).symm


/-- The finite-volume Ising partition function is unconditionally strictly positive for every finite
vertex type `V` (since `V → Bool` is always inhabited). -/
theorem isingPartition_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    0 < isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact Finset.sum_pos (fun ω _ ↦ isingBoltzmannWeight_pos β J h ω) Finset.univ_nonempty

/-- Finite-volume Ising log-partition pressure $\Psi_V(\beta, J, h) = \log Z_V(\beta, J, h)$. -/
noncomputable def isingPressure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ℝ := Real.log (isingPartition β J h)

/-- Definitional unfolding of the finite-volume Ising pressure `isingPressure`. -/
theorem isingPressure_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPressure β J h = Real.log (isingPartition β J h) := rfl

/-- Finite-volume Ising Boltzmann–Gibbs probability measure $\mu_{\beta, J, h}$ on `V → Bool`,
defined via `latticeGibbsMeasure` of `isingBoltzmannWeight`. -/
noncomputable def isingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ (isingBoltzmannWeight β J h)

/-- Definitional unfolding of the finite-volume Ising Gibbs measure `isingGibbsMeasure`. -/
theorem isingGibbsMeasure_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsMeasure β J h =
      @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _
        (isingBoltzmannWeight β J h) := rfl

/-- The finite-volume Ising Gibbs measure is a probability measure for all parameters. -/
instance instIsProbabilityMeasureIsingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) : IsProbabilityMeasure (isingGibbsMeasure β J h) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact isProbabilityMeasure_latticeGibbsMeasure
    (fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le) (isingPartition_pos β J h)

/-- Real singleton mass $\mu_{\beta, J, h}(\{\omega\}) = w_{\beta, J, h}(\omega) / Z_V(\beta, J, h)$
of a spin configuration $\omega$. -/
@[simp, grind =] theorem isingGibbsMeasure_real_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    (isingGibbsMeasure β J h).real {ω} =
      isingBoltzmannWeight β J h ω / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  classical change (latticeGibbsMeasure (isingBoltzmannWeight β J h)).real {ω} = _
  rw [latticeGibbsMeasure_real_apply (fun η ↦ (isingBoltzmannWeight_pos β J h η).le)]
  simp [isingPartition_def]

/-- `ℝ≥0∞`-valued singleton mass of $\omega$ under `isingGibbsMeasure β J h`. -/
@[simp, grind =] theorem isingGibbsMeasure_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    isingGibbsMeasure β J h {ω} =
      ENNReal.ofReal (isingBoltzmannWeight β J h ω / isingPartition β J h) := by
  have hreal := isingGibbsMeasure_real_singleton β J h ω
  rw [measureReal_def] at hreal; rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Expectation $\langle f \rangle_{\beta, J, h} = \int f\,d\mu_{\beta, J, h}$ of an observable
$f : (V \to \mathrm{Bool}) \to \mathbb{R}$ under the Ising Gibbs measure. -/
noncomputable def isingExpect {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : ℝ := ∫ ω, f ω ∂isingGibbsMeasure β J h

/-- Definitional unfolding of the Ising Gibbs expectation `isingExpect`. -/
theorem isingExpect_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : isingExpect β J h f = ∫ ω, f ω ∂isingGibbsMeasure β J h := rfl

/-- Unconditional `tsum` expansion of the Ising Gibbs expectation. -/
theorem isingExpect_eq_tsum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : isingExpect β J h f =
      (∑' ω : V → Bool, isingBoltzmannWeight β J h ω * f ω) / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  change ∫ ω, f ω ∂latticeGibbsMeasure (isingBoltzmannWeight β J h) = _
  rw [integral_latticeGibbsMeasure (fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le), tsum_fintype]
  rfl

/-- Explicit finite-sum formula for `isingExpect` over `Fintype.ofFinite (V → Bool)`. -/
theorem isingExpect_eq_sum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (f : (V → Bool) → ℝ) : isingExpect β J h f =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun ω ↦ isingBoltzmannWeight β J h ω * f ω)) / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [isingExpect_eq_tsum, tsum_fintype]

/-- Multi-spin covariance $\mathrm{Cov}_{\beta, J, h}(A, B) =
\langle \sigma_A \sigma_B \rangle_{\beta, J, h} -
\langle \sigma_A \rangle_{\beta, J, h}\langle \sigma_B \rangle_{\beta, J, h}$. -/
noncomputable def isingSpinCov {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : ℝ :=
  isingExpect β J h (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
    isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B)

/-- Definitional unfolding of the multi-spin covariance `isingSpinCov`. -/
theorem isingSpinCov_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : isingSpinCov β J h A B =
      isingExpect β J h (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
        isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B) := rfl

/-- Multi-spin covariance is symmetric in its two subset arguments. -/
theorem isingSpinCov_comm {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : isingSpinCov β J h A B = isingSpinCov β J h B A := by
  simp only [isingSpinCov_def, mul_comm (isingExpect β J h (isingSpinProd A))]
  congr 2 with ω; ring

end IsingDefs

section IsingCorrelationAndSymmetry

/-- **Holley domination for ferromagnetic Ising Boltzmann weights**: if $\beta \ge 0$, $J$ is
ferromagnetic, and $h \le h'$ coordinatewise, then $w_{\beta, J, h} \preceq_{\mathrm{H}}
w_{\beta, J, h'}$. -/
theorem holleyDominates_isingBoltzmannWeight {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h h' : V → ℝ} (hh : h ≤ h') :
    HolleyDominates (isingBoltzmannWeight β J h) (isingBoltzmannWeight β J h') := by
  refine ⟨fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le,
    fun ω ↦ (isingBoltzmannWeight_pos β J h' ω).le, fun ω η ↦ ?_⟩
  simp only [isingBoltzmannWeight_def, ← Real.exp_add, Real.exp_le_exp, isingHamiltonian_def]
  have hquad : 0 ≤ ∑ i : V, ∑ j : V, J i j *
      (isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j) +
        isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j) -
        (isingSpin (ω i) * isingSpin (ω j) + isingSpin (η i) * isingSpin (η j))) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hsq : ∀ b : Bool, isingSpin b * isingSpin b = 1 := fun b ↦ by cases b <;> norm_num
      simp only [Pi.sup_apply, Pi.inf_apply, hsq]; ring_nf; exact le_rfl
    · simp only [Pi.sup_apply, Pi.inf_apply]
      exact mul_nonneg (hJ i j hij)
        (sub_nonneg.mpr (isingSpin_supermodular (ω i) (η i) (ω j) (η j)))
  have hlin : 0 ≤ ∑ i : V, (h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
      (h i * isingSpin (ω i) + h' i * isingSpin (η i))) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmod := isingSpin_sup_add_inf (ω i) (η i)
    have hmono : isingSpin (η i) ≤ isingSpin ((ω ⊔ η) i) :=
      monotone_isingSpin ((le_sup_right : η ≤ ω ⊔ η) i)
    have hsub_eq : isingSpin ((ω ⊓ η) i) - isingSpin (ω i) =
        isingSpin (η i) - isingSpin ((ω ⊔ η) i) := by
      simp only [Pi.sup_apply, Pi.inf_apply]; linarith
    rw [show h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
          (h i * isingSpin (ω i) + h' i * isingSpin (η i)) =
        (h' i - h i) * (isingSpin ((ω ⊔ η) i) - isingSpin (η i)) by
      linear_combination h i * hsub_eq]
    exact mul_nonneg (sub_nonneg.mpr (hh i)) (sub_nonneg.mpr hmono)
  have hexp_diff :
      (-β * (-(1 / 2 : ℝ) *
            (∑ i : V, ∑ j : V, J i j * isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j)) -
          ∑ i : V, h' i * isingSpin ((ω ⊔ η) i)) +
        -β * (-(1 / 2 : ℝ) *
            (∑ i : V, ∑ j : V, J i j * isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j)) -
          ∑ i : V, h i * isingSpin ((ω ⊓ η) i))) -
      (-β * (-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
          ∑ i : V, h i * isingSpin (ω i)) +
        -β * (-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (η i) * isingSpin (η j)) -
          ∑ i : V, h' i * isingSpin (η i))) =
      (β / 2) * (∑ i : V, ∑ j : V, J i j *
        (isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j) +
          isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j) -
          (isingSpin (ω i) * isingSpin (ω j) + isingSpin (η i) * isingSpin (η j)))) +
      β * ∑ i : V, (h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
        (h i * isingSpin (ω i) + h' i * isingSpin (η i))) := by
    simp_rw [mul_sub, mul_add, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  linarith [add_nonneg (mul_nonneg (by linarith : 0 ≤ β / 2) hquad) (mul_nonneg hβ hlin)]

/-- **Ferromagnetic log-supermodularity**: when $\beta \ge 0$ and $J$ is ferromagnetic, the Ising
Boltzmann weight $w_{\beta, J, h}$ is log-supermodular on `V → Bool` for every external field $h$.
-/
theorem isLogSupermodular_isingBoltzmannWeight {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) :
    IsLogSupermodular (isingBoltzmannWeight β J h) :=
  isLogSupermodular_iff_holleyDominates.mpr (holleyDominates_isingBoltzmannWeight hβ hJ le_rfl)

/-- **Ferromagnetic Ising FKG inequality**: if $\beta \ge 0$ and $J$ is ferromagnetic, any two
monotone nondecreasing observables $f, g : (V \to \mathrm{Bool}) \to \mathbb{R}$ are positively
correlated under $\mu_{\beta, J, h}$. -/
theorem isingExpect_mul_ge_of_monotone {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) {f g : (V → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    isingExpect β J h f * isingExpect β J h g ≤ isingExpect β J h (fun ω ↦ f ω * g ω) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact fkg_integral_latticeGibbsMeasure (isLogSupermodular_isingBoltzmannWeight hβ hJ h)
    (isingPartition_pos β J h) hf hg

/-- Pairwise single-site spin covariances $\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\})$ are
nonnegative in any ferromagnetic Ising model with $\beta \ge 0$. -/
theorem isingSpinCov_singleton_nonneg {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) (i j : V) :
    0 ≤ isingSpinCov β J h {i} {j} := by
  have hmono : ∀ k : V, Monotone (isingSpinProd ({k} : Finset V)) := fun k ω η hωη ↦ by
    simp only [isingSpinProd_singleton]; exact monotone_isingSpin (hωη k)
  rw [isingSpinCov_def, sub_nonneg]
  exact isingExpect_mul_ge_of_monotone hβ hJ h (hmono i) (hmono j)

/-- **Holley external-field monotonicity**: in a ferromagnetic Ising model with $\beta \ge 0$,
increasing $h \le h'$ coordinatewise increases $\langle f \rangle_{\beta, J, h}$ for every monotone
nondecreasing observable $f$. -/
theorem isingExpect_mono_field {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h h' : V → ℝ} (hh : h ≤ h')
    {f : (V → Bool) → ℝ} (hf : Monotone f) :
    isingExpect β J h f ≤ isingExpect β J h' f := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact holley_integral_latticeGibbsMeasure (holleyDominates_isingBoltzmannWeight hβ hJ hh)
    (isingPartition_pos β J h) (isingPartition_pos β J h') hf

/-- At zero external field $h = 0$, the Ising Hamiltonian is invariant under global spin-flip:
$H_{J, 0}(\bar{\omega}) = H_{J, 0}(\omega)$. -/
theorem isingHamiltonian_zero_flipConfig {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (ω : V → Bool) : isingHamiltonian J 0 (flipConfig ω) = isingHamiltonian J 0 ω := by
  simp only [isingHamiltonian_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    isingSpin_flipConfig]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At zero external field $h = 0$, the Ising Boltzmann weight is invariant under `flipConfig`. -/
theorem isingBoltzmannWeight_zero_flipConfig {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    isingBoltzmannWeight β J 0 (flipConfig ω) = isingBoltzmannWeight β J 0 ω := by
  rw [isingBoltzmannWeight_def, isingHamiltonian_zero_flipConfig, ← isingBoltzmannWeight_def]

/-- Zero-field $\mathbb{Z}_2$ spin-flip symmetry on singleton `ℝ≥0∞` masses:
$\mu_{\beta, J, 0}(\{\bar{\omega}\}) = \mu_{\beta, J, 0}(\{\omega\})$. -/
theorem isingGibbsMeasure_zero_flipConfig_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (ω : V → Bool) :
    isingGibbsMeasure β J 0 {flipConfig ω} = isingGibbsMeasure β J 0 {ω} := by
  rw [isingGibbsMeasure_singleton, isingGibbsMeasure_singleton,
    isingBoltzmannWeight_zero_flipConfig]

/-- Zero-field $\mathbb{Z}_2$ spin-flip symmetry on real singleton probabilities. -/
theorem isingGibbsMeasure_real_zero_flipConfig_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (ω : V → Bool) :
    (isingGibbsMeasure β J 0).real {flipConfig ω} = (isingGibbsMeasure β J 0).real {ω} := by
  rw [isingGibbsMeasure_real_singleton, isingGibbsMeasure_real_singleton,
    isingBoltzmannWeight_zero_flipConfig]

/-- Pushing `isingGibbsMeasure β J 0` forward along `flipConfig` leaves the measure invariant. -/
theorem map_flipConfig_isingGibbsMeasure_zero {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) :
    (isingGibbsMeasure β J 0).map flipConfig = isingGibbsMeasure β J 0 := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  ext s hs; rw [Measure.map_apply measurable_flipConfig hs]
  have hs_sum (t : Set (V → Bool)) : isingGibbsMeasure β J 0 t =
      ∑ ω : V → Bool, t.indicator (fun η ↦ isingGibbsMeasure β J 0 {η}) ω := by
    have ht : t = ⋃ ω ∈ t.toFinset, ({ω} : Set (V → Bool)) := by ext ω; simp
    nth_rw 1 [ht]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ measurableSet_singleton ω),
      ← Finset.sum_indicator_subset _ t.toFinset.subset_univ]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ t <;> simp [hω]
  rw [hs_sum (flipConfig ⁻¹' s), hs_sum s, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hpre : flipConfig ω ∈ flipConfig ⁻¹' s ↔ ω ∈ s := by
    rw [Set.mem_preimage, flipConfig_flipConfig]
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem (hpre.mpr hω), Set.indicator_of_mem hω,
      isingGibbsMeasure_zero_flipConfig_singleton]
  · rw [Set.indicator_of_notMem (mt hpre.mp hω), Set.indicator_of_notMem hω]

/-- **Odd-spin vanishing at zero external field**: if $|A|$ is odd, then
$\langle \sigma_A \rangle_{\beta, J, 0} = 0$ for all $\beta \in \mathbb{R}$ and $J$. -/
theorem isingExpect_isingSpinProd_zero_eq_zero_of_odd {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) {A : Finset V} (hA : Odd A.card) :
    isingExpect β J 0 (isingSpinProd A) = 0 := by
  have hmap : isingExpect β J 0 (isingSpinProd A) =
      ∫ ω, isingSpinProd A (flipConfig ω) ∂isingGibbsMeasure β J 0 := by
    rw [isingExpect_def, ← integral_map measurable_flipConfig.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, map_flipConfig_isingGibbsMeasure_zero]
  have hflip : (fun ω : V → Bool ↦ isingSpinProd A (flipConfig ω)) =
      fun ω ↦ -isingSpinProd A ω := by
    ext ω; rw [isingSpinProd_flipConfig, hA.neg_one_pow, neg_one_mul]
  rw [hflip, integral_neg, ← isingExpect_def] at hmap; linarith

end IsingCorrelationAndSymmetry

section IsingCumulantsAndConvexity

private lemma isingBoltzmannWeight_line {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) (t : ℝ) (ω : V → Bool) : isingBoltzmannWeight β J (h + t • v) ω =
      isingBoltzmannWeight β J h ω * Real.exp (t * (β * ∑ i : V, v i * isingSpin (ω i))) := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← Real.exp_add]
  congr 1; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

private lemma hasDerivAt_isingBoltzmannWeight_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) (ω : V → Bool) :
    HasDerivAt (fun s : ℝ ↦ isingBoltzmannWeight β J (h + s • v) ω)
      (isingBoltzmannWeight β J (h + t • v) ω * (β * ∑ i : V, v i * isingSpin (ω i))) t := by
  set L : ℝ := β * ∑ i : V, v i * isingSpin (ω i)
  rw [funext fun s ↦ isingBoltzmannWeight_line β J h v s ω]
  refine (((hasDerivAt_id t).mul_const L).exp.const_mul
    (isingBoltzmannWeight β J h ω)).congr_deriv ?_
  rw [isingBoltzmannWeight_line]; simp only [id_eq, one_mul, L]; ring

private lemma hasDerivAt_isingPartition_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingPartition β J (h + s • v))
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool))) fun ω ↦
        isingBoltzmannWeight β J (h + t • v) ω * (β * ∑ i : V, v i * isingSpin (ω i))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact HasDerivAt.fun_sum fun ω _ ↦ hasDerivAt_isingBoltzmannWeight_line β J h v t ω

private lemma hasDerivAt_isingPressure_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingPressure β J (h + s • v))
      (β * isingExpect β J (h + t • v) (fun ω ↦ ∑ i : V, v i * isingSpin (ω i))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  refine ((hasDerivAt_isingPartition_line β J h v t).log
    (isingPartition_pos β J (h + t • v)).ne').congr_deriv ?_
  rw [isingExpect_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma hasDerivAt_isingExpect_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (h + s • v) f)
      (β * (isingExpect β J (h + t • v) (fun ω ↦ f ω * ∑ i : V, v i * isingSpin (ω i)) -
        isingExpect β J (h + t • v) f *
          isingExpect β J (h + t • v) (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [funext fun s ↦ isingExpect_eq_sum β J (h + s • v) f]
  have hd_num : HasDerivAt
      (fun s : ℝ ↦ ∑ ω : V → Bool, isingBoltzmannWeight β J (h + s • v) ω * f ω)
      (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i)) * f ω) t :=
    HasDerivAt.fun_sum fun ω _ ↦
      (hasDerivAt_isingBoltzmannWeight_line β J h v t ω).mul_const (f ω)
  have hZpos := isingPartition_pos β J (h + t • v)
  refine (hd_num.div (hasDerivAt_isingPartition_line β J h v t) hZpos.ne').congr_deriv ?_
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  have hZ : isingPartition β J (h + t • v) ≠ 0 := hZpos.ne'
  have h1 : (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i)) * f ω) =
      β * ∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (f ω * ∑ i : V, v i * isingSpin (ω i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i))) =
      β * ∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        ∑ i : V, v i * isingSpin (ω i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; field_simp [hZ]

private lemma isingExpect_linear_spin {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : isingExpect β J h (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)) =
      ∑ i : V, v i * isingExpect β J h (isingSpinProd {i}) := by
  simp only [isingExpect_def, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinProd_singleton, integral_const_mul]

private lemma isingExpect_centered_sq_expand {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) :
    isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) =
      isingExpect β J h (fun ω ↦ (∑ i : V, v i * isingSpin (ω i)) ^ 2) -
        isingExpect β J h (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)) ^ 2 := by
  set m : V → ℝ := fun i ↦ isingExpect β J h (isingSpinProd {i})
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  set c : ℝ := ∑ i : V, v i * m i
  have hL_expect : isingExpect β J h L = c := isingExpect_linear_spin β J h v
  have hsub : (fun ω : V → Bool ↦ (∑ i : V, v i * (isingSpin (ω i) - m i)) ^ 2) =
      fun ω ↦ (L ω ^ 2 - 2 * c * L ω) + c ^ 2 := by
    ext ω; rw [show (∑ i : V, v i * (isingSpin (ω i) - m i)) = L ω - c by
      simp only [L, c, mul_sub, Finset.sum_sub_distrib]]; ring
  rw [hsub, isingExpect_def, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, ← isingExpect_def, hL_expect]; ring

private lemma isingSpinCov_quad_eq_variance {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : (∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j}) =
      isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) := by
  rw [isingExpect_centered_sq_expand, isingExpect_linear_spin]
  set m : V → ℝ := fun i ↦ isingExpect β J h (isingSpinProd {i})
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  have hL2 : isingExpect β J h (fun ω ↦ L ω ^ 2) =
      ∑ i : V, ∑ j : V, v i * v j *
        isingExpect β J h (fun ω ↦ isingSpinProd {i} ω * isingSpinProd {j} ω) := by
    have hexp : (fun ω : V → Bool ↦ L ω ^ 2) =
        fun ω ↦ ∑ i : V, ∑ j : V, v i * v j * (isingSpin (ω i) * isingSpin (ω j)) := by
      ext ω; simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, isingExpect_def, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [isingSpinProd_singleton, integral_const_mul, isingExpect_def]
  have hc2 : (∑ i : V, v i * m i) ^ 2 = ∑ i : V, ∑ j : V, v i * v j * (m i * m j) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL2, hc2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinCov_def, m]; ring

/-- Along any external-field line $t \mapsto h + t v$, the Ising log-partition pressure
$\psi(t) = \Psi_V(\beta, J, h + t v)$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_isingPressure_line {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ isingPressure β J (h + t • v)) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hZ : ContDiff ℝ ⊤ (fun t : ℝ ↦ isingPartition β J (h + t • v)) := by
    have hfun : (fun t : ℝ ↦ isingPartition β J (h + t • v)) =
        fun t ↦ ∑ ω : V → Bool, isingBoltzmannWeight β J h ω *
          Real.exp (t * (β * ∑ i : V, v i * isingSpin (ω i))) :=
      funext fun t ↦ Finset.sum_congr rfl fun ω _ ↦ isingBoltzmannWeight_line β J h v t ω
    rw [hfun]; exact ContDiff.sum fun _ _ ↦ by fun_prop
  exact hZ.log fun t ↦ (isingPartition_pos β J (h + t • v)).ne'

/-- First directional log-partition cumulant identity:
$\left.\frac{d}{dt}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta \sum_{i \in V} v_i \langle \sigma_{\{i\}} \rangle_{\beta, J, h}$. -/
theorem deriv_isingPressure_line_zero {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : deriv (fun t : ℝ ↦ isingPressure β J (h + t • v)) 0 =
      β * ∑ i : V, v i * isingExpect β J h (isingSpinProd {i}) := by
  rw [(hasDerivAt_isingPressure_line β J h v 0).deriv, zero_smul, add_zero,
    isingExpect_linear_spin]

private lemma hasDerivAt_deriv_isingPressure_line {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ isingPressure β J (h + s • v)))
      (β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J (h + t • v) {i} {j}) t := by
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  rw [funext fun s ↦ (hasDerivAt_isingPressure_line β J h v s).deriv]
  refine ((hasDerivAt_isingExpect_line β J h v L t).const_mul β).congr_deriv ?_
  have hcov := (isingSpinCov_quad_eq_variance β J (h + t • v) v).trans
    (isingExpect_centered_sq_expand β J (h + t • v) v)
  rw [show (fun ω : V → Bool ↦ L ω * L ω) = fun ω ↦ L ω ^ 2 from funext fun _ ↦ (sq _).symm]
  calc
    β * (β * (isingExpect β J (h + t • v) (fun ω ↦ L ω ^ 2) -
        isingExpect β J (h + t • v) L * isingExpect β J (h + t • v) L))
      = β ^ 2 * (isingExpect β J (h + t • v) (fun ω ↦ L ω ^ 2) -
          isingExpect β J (h + t • v) L ^ 2) := by ring
    _ = β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J (h + t • v) {i} {j} := by
      rw [← hcov]

/-- Second directional log-partition cumulant identity in covariance form:
$\left.\frac{d^2}{dt^2}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta^2 \sum_{i \in V}\sum_{j \in V} v_i v_j\,\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\})$. -/
theorem deriv_deriv_isingPressure_line_zero {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 =
      β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j} := by
  rw [(hasDerivAt_deriv_isingPressure_line β J h v 0).deriv, zero_smul, add_zero]

/-- Second directional log-partition cumulant identity in centered variance form:
$\left.\frac{d^2}{dt^2}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta^2 \bigl\langle (\sum_{i \in V} v_i (s(\omega_i) -
\langle \sigma_{\{i\}} \rangle_{\beta, J, h}))^2 \bigr\rangle_{\beta, J, h}$. -/
theorem deriv_deriv_isingPressure_line_zero_eq_variance {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) :
    deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 =
      β ^ 2 * isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) := by
  rw [deriv_deriv_isingPressure_line_zero, isingSpinCov_quad_eq_variance]

/-- Nonnegativity of the second directional derivative of the Ising log-partition pressure. -/
theorem deriv_deriv_isingPressure_line_zero_nonneg {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 := by
  rw [deriv_deriv_isingPressure_line_zero_eq_variance]
  exact mul_nonneg (sq_nonneg β) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Positive-semidefiniteness of the Ising susceptibility / spin covariance matrix**: for all
$\beta \in \mathbb{R}$, $J \in \mathbb{R}^{V \times V}$, and $h \in \mathbb{R}^V$, the matrix
$(\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\}))_{i, j \in V}$ is symmetric positive-semidefinite. -/
theorem posSemidef_isingSpinCov_matrix {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : (Matrix.of fun i j : V ↦ isingSpinCov β J h {i} {j}).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [isingSpinCov_comm])
    fun v ↦ ?_
  have hquad : dotProduct (star v)
      (mulVec (Matrix.of fun i j : V ↦ isingSpinCov β J h {i} {j}) v) =
      ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j} := by
    simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, isingSpinCov_quad_eq_variance]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Convexity of the Ising log-partition pressure** $h \mapsto \Psi_V(\beta, J, h)$ on
$\mathbb{R}^V$ for arbitrary couplings $J$ and inverse temperature $\beta$. -/
theorem convexOn_isingPressure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    ConvexOn ℝ Set.univ (isingPressure β J) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ isingPressure β J (h₁ + t • (h₂ - h₁))
  have hconv : ConvexOn ℝ Set.univ φ := convexOn_univ_of_deriv2_nonneg
    (fun t ↦ (hasDerivAt_isingPressure_line β J h₁ (h₂ - h₁) t).differentiableAt)
    (fun t ↦ (hasDerivAt_deriv_isingPressure_line β J h₁ (h₂ - h₁) t).differentiableAt)
    (fun t ↦ by
      change 0 ≤ deriv (deriv φ) t
      rw [(hasDerivAt_deriv_isingPressure_line β J h₁ (h₂ - h₁) t).deriv,
        isingSpinCov_quad_eq_variance]
      exact mul_nonneg (sq_nonneg β) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hseg := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hcomb : h₁ + (a • (0 : ℝ) + b • (1 : ℝ)) • (h₂ - h₁) = a • h₁ + b • h₂ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero, zero_add,
      mul_one]; rw [eq_sub_of_add_eq hab]; ring
  simpa only [φ, hcomb, zero_smul, add_zero, one_smul, add_sub_cancel] using hseg

end IsingCumulantsAndConvexity


end ProbabilityTheory
end
