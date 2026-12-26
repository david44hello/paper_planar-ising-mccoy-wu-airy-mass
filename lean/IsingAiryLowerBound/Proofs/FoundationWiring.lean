-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.External.FoundationA.Dominators
public import IsingAiryLowerBound.External.FoundationA.State
public import IsingAiryLowerBound.External.FoundationA.StripMass
public import IsingAiryLowerBound.External.Spectral.DenseGap

@[expose] public section

/-!
# Shared Ising Foundation Wiring (Thermodynamic Limit, Strip Transfer Mass, and Spectral Gap)

Connects the vendored infinite-volume ferromagnetic Ising foundation (`External/FoundationA/`)
and Osterwalder–Schrader spectral-gap extraction (`External/Spectral/`) into the library:

1. **FKG / association dominance for smeared lattice fields (`LatticeApprox`):**
   adapts `LatticeGibbs.Tests` (`state_fkg`, `state_linear_bound`) and `PartTwoCore.Spectral.fkg_cancel`
   to pass sign cancellation and covariance domination from finite-volume/infinite-volume
   ferromagnetic Ising states to scaling-limit covariances.
2. **Dense spectral-gap extraction (`DenseSpectralData`, `spectral_mass_gap_of_dense_data`):**
   combines `LatticeApprox.dominate` with `PartTwoCore.Spectral.shifted_grid_gap` to deduce
   `ν ≤ m` from shifted-grid exponential decay `Spectral.heat ρ (max (t - 1) 0) ≤ C exp(-ν t)`
   WITHOUT assuming `massGap_ge_of_exp_decay`, `covCont_anti`, or `covCont_0_nonneg`.
3. **Strip transfer-operator physical mass (`strip_isingRow_physical_mass`):**
   connects an interacting ferromagnetic Ising strip transfer operator `TransferGap.Strip.isingRow`
   to strictly positive mass `m = -R log(λ₁ / λ₀)` and exponential row-covariance decay.
4. **Infinite-volume GHS and Griffiths II re-exports (`LatticeGibbs`):**
   makes infinite-volume `state_monomial_mono`, `griffiths_twoPt_mono`, `ghs_cov_antitone`,
   `plus_cov_le_state`, `state_ghs`, and `ghs_mag_deriv_bound` available to `Paper/Statements.lean`.
-/

namespace IsingAiryLowerBound.Proofs

open Filter LatticeGibbs MeasureTheory PartTwoCore TransferGap
open scoped Topology Real

noncomputable section

/-- A sequence of smeared local fields on the same lattice `S`. The normalizations
and finite supports may depend on the scale parameter `r : R`. -/
structure LatticeApprox (S I R : Type) [DecidableEq S] [Fintype I] where
  test : R → Tests S I
  coupling : R → S → S → ℝ
  boundary : R → Boundary
  field : R → S → ℝ
  ferro : ∀ r, Ferro (coupling r)
  pos : ∀ r x, 0 ≤ field r x
  left : R → Equiv.Perm S
  right : R → Equiv.Perm S

namespace LatticeApprox

variable {S I R : Type} [DecidableEq S] [Fintype I] (D : LatticeApprox S I R)
  {l : Filter R} [l.NeBot]

/-- Infinite-volume Ising state at scale `r`. -/
def law (r : R) := state (D.coupling r) (D.boundary r) (D.field r)

/-- Smeared Lipschitz observable at scale `r`. -/
def a (r : R) := (D.test r).A

/-- Dominating linear smeared field at scale `r`. -/
def b (r : R) := (D.test r).B

/-- Covariance between translated/reflected observables at scale `r`. -/
def cross (X Y : R → Equiv.Perm S → (S → Bool) → ℝ) (r : R) :=
  cov (D.law r) (X r (D.left r)) (Y r (D.right r))

/-- FKG sign inequalities and cross-term cancellation inherited by the scaling limit. -/
theorem signs {aa ab ba bb : ℝ}
    (haa : Tendsto (D.cross D.a D.a) l (𝓝 aa))
    (hab : Tendsto (D.cross D.a D.b) l (𝓝 ab))
    (hba : Tendsto (D.cross D.b D.a) l (𝓝 ba))
    (hbb : Tendsto (D.cross D.b D.b) l (𝓝 bb)) :
    0 ≤ bb - ba + ab - aa ∧ 0 ≤ bb + ba - ab - aa ∧ aa ≤ bb := by
  have hp := ge_of_tendsto (((hbb.sub hba).add hab).sub haa)
    (Eventually.of_forall fun r =>
      ((D.test r).state_fkg (D.ferro r) (D.pos r) (D.boundary r) (D.left r) (D.right r)).1)
  have hn := ge_of_tendsto (((hbb.add hba).sub hab).sub haa)
    (Eventually.of_forall fun r =>
      ((D.test r).state_fkg (D.ferro r) (D.pos r) (D.boundary r) (D.left r) (D.right r)).2)
  exact ⟨hp, hn, Spectral.fkg_cancel hp hn⟩

/-- Linear majorant controlling `cov(B_left, B_right)` from a pairwise bound `G r`. -/
def majorant (G : R → ℝ) (r : R) :=
  (∑ x ∈ (D.test r).support, (D.test r).coeff x) ^ 2 * G r

/-- Pass a uniform pairwise two-point upper bound to the limiting linear covariance `bb`. -/
theorem linear {bb c : ℝ} (hbb : Tendsto (D.cross D.b D.b) l (𝓝 bb)) (G : R → ℝ)
    (pair : ∀ᶠ r in l, ∀ x ∈ (D.test r).support, ∀ y ∈ (D.test r).support,
      cov (D.law r) (coord (D.left r x)) (coord (D.right r y)) ≤ G r)
    (bound : ∀ᶠ r in l, D.majorant G r ≤ c) : bb ≤ c := by
  refine le_of_tendsto hbb ?_
  filter_upwards [pair, bound] with r hp hc
  exact ((D.test r).state_linear_bound (D.ferro r) (D.pos r)
    (D.boundary r) (D.left r) (D.right r) (G r) hp).trans hc

/-- Direct covariance domination `aa ≤ bb` when mixed cross limits are not needed:
FKG cross terms cancel at each scale before passing to the limit. -/
theorem dominate {aa bb : ℝ}
    (haa : Tendsto (D.cross D.a D.a) l (𝓝 aa))
    (hbb : Tendsto (D.cross D.b D.b) l (𝓝 bb)) : aa ≤ bb := by
  refine le_of_tendsto_of_tendsto haa hbb (Eventually.of_forall fun r => ?_)
  have h := (D.test r).state_fkg (D.ferro r) (D.pos r) (D.boundary r) (D.left r) (D.right r)
  exact Spectral.fkg_cancel h.1 h.2

end LatticeApprox

/-- Osterwalder–Schrader spectral-gap extraction via a total family of smeared observables
dominated in the scaling limit by the heat form `Spectral.heat ρ`. -/
theorem spectral_mass_gap_of_dense_family {S H α : Type} {I : α → Type}
    [DecidableEq S] [∀ i, Fintype (I i)]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (x : α → H) (hx : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤)
    (σ : α → Measure ℝ) [∀ i, IsFiniteMeasure (σ i)]
    (hs : ∀ i, ∀ᵐ e ∂σ i, 0 ≤ e)
    (D : ∀ i, ℝ → LatticeApprox S (I i) ℕ) (bb : α → ℝ → ℝ)
    (gapLocal : ∀ i t, 0 ≤ t →
      Tendsto ((D i t).cross (D i t).a (D i t).a) atTop (𝓝 (Spectral.heat (σ i) t)))
    (gapLinear : ∀ i t, 0 ≤ t →
      Tendsto ((D i t).cross (D i t).b (D i t).b) atTop (𝓝 (bb i t)))
    (ρ : Measure ℝ)
    (gapCover : ∀ i, ∃ C ≥ 0, ∀ t ≥ 0, bb i t ≤ C * Spectral.heat ρ t)
    (ν m : ℝ) (E : H →L[ℂ] H)
    (gapSpectral : ∀ i, σ i (Set.Iio ν) = ENNReal.ofReal (‖E (x i)‖ ^ 2))
    (gapBottom : m < ν → E ≠ 0)
    (hd : ∃ C ≥ 0, ∀ t ≥ 0, Spectral.heat ρ (max (t - 1) 0) ≤ C * Real.exp (-ν * t)) :
    ν ≤ m := by
  obtain ⟨C, _, hC⟩ := hd
  apply Spectral.shifted_grid_gap x hx σ hs E gapSpectral gapBottom one_pos
    (Spectral.heat ρ) (C := C)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : 1 ≤ (n : ℝ) * 1 := by rw [mul_one]; exact_mod_cast hn
    have h := hC ((n : ℝ) * 1) (by linarith)
    rwa [max_eq_left (by linarith : 0 ≤ (n : ℝ) * 1 - 1)] at h
  · intro i
    obtain ⟨c, hc, hi⟩ := gapCover i
    exact ⟨c, hc, fun t ht =>
      ((D i t).dominate (gapLocal i t ht) (gapLinear i t ht)).trans (hi t ht)⟩

/-- Total-family spectral data at a single coupling value `u > 0`, linking the reference
heat measure `ρ` to the continuum mass gap `m` via lattice FKG domination (`LatticeApprox`)
and spectral projections `cut ν`. -/
structure DenseSpectralData (ρ : Measure ℝ) (m : ℝ) where
  S : Type
  H : Type
  Labels : Type
  I : Labels → Type
  [dec : DecidableEq S]
  [fin : ∀ i, Fintype (I i)]
  [norm : NormedAddCommGroup H]
  [space : NormedSpace ℂ H]
  x : Labels → H
  total : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤
  σ : Labels → Measure ℝ
  [finite : ∀ i, IsFiniteMeasure (σ i)]
  positive : ∀ i, ∀ᵐ e ∂σ i, 0 ≤ e
  D : ∀ i, ℝ → LatticeApprox S (I i) ℕ
  bb : Labels → ℝ → ℝ
  localLimit : ∀ i t, 0 ≤ t →
    Tendsto ((D i t).cross (D i t).a (D i t).a) atTop (𝓝 (Spectral.heat (σ i) t))
  linearLimit : ∀ i t, 0 ≤ t →
    Tendsto ((D i t).cross (D i t).b (D i t).b) atTop (𝓝 (bb i t))
  cover : ∀ i, ∃ C ≥ 0, ∀ t ≥ 0, bb i t ≤ C * Spectral.heat ρ t
  cut : ℝ → H →L[ℂ] H
  scalar : ∀ ν i, σ i (Set.Iio ν) = ENNReal.ofReal (‖cut ν (x i)‖ ^ 2)
  bottom : ∀ ν, m < ν → cut ν ≠ 0

attribute [instance] DenseSpectralData.dec DenseSpectralData.fin
  DenseSpectralData.norm DenseSpectralData.space DenseSpectralData.finite

/-- Extracted mass-gap lower bound `ν ≤ m` from exponential decay of the shifted heat form
`Spectral.heat ρ (max (t - 1) 0)` and `DenseSpectralData ρ m`. -/
theorem massGap_ge_of_denseSpectralData {ρ : Measure ℝ} {m : ℝ} (Z : DenseSpectralData ρ m)
    {ν : ℝ} (hd : ∃ C ≥ 0, ∀ t ≥ 0, Spectral.heat ρ (max (t - 1) 0) ≤ C * Real.exp (-ν * t)) :
    ν ≤ m :=
  spectral_mass_gap_of_dense_family (I := Z.I) Z.x Z.total Z.σ Z.positive Z.D Z.bb
    Z.localLimit Z.linearLimit ρ Z.cover ν m (Z.cut ν) (Z.scalar ν) (Z.bottom ν) hd

/-- Physical strip mass and exponential row-covariance decay for an interacting ferromagnetic
Ising strip transfer operator `TransferGap.Strip.isingRow`. -/
theorem strip_isingRow_physical_mass {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → I → ℝ) (g J : I → ℝ) (hJ : ∀ i, 0 ≤ J i) {i : I} (hi : 0 < J i)
    {R : ℝ} (hR : 0 < R) :
    let t := Strip.isingRow K g J hJ
    0 < t.mass R ∧
    (∃ j : Strip.CenteredIndex (I → Bool),
      t.mass R = -R * Real.log (t.eigenvalue j.val / t.eigenvalue topEigIdx) ∧
      ∀ k : Strip.CenteredIndex (I → Bool), t.eigenvalue k.val ≤ t.eigenvalue j.val) ∧
    (∀ (f g' : (I → Bool) → ℝ) (n : ℕ),
      |t.rowCov f g' n| ≤ ‖t.embed f‖ * ‖t.embed g'‖ * Real.exp (-t.mass R * (n / R))) := by
  let t := Strip.isingRow K g J hJ
  have hint : t.Interacting := Strip.isingRow_interacting K g J hJ hi
  obtain ⟨j, hj, hmax⟩ := t.exists_second hint
  refine ⟨t.mass_pos hint hR, ⟨j, ?_, hmax⟩, fun f g' n => t.physical_decay hint hR f g' n⟩
  change -R * Real.log ‖t.centered‖ = -R * Real.log (t.ratio j)
  rw [hj]

end
end IsingAiryLowerBound.Proofs
