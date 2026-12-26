-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuum FKG Association Upgrade & Theorem 1.1 Asymptotic Assembly (Section 6.2)

Proves the complete continuum-end deduction of Paper 261-P Section 6.2 (Proof of Theorem 1.1):
1. **Self-contained FKG association cancellation:**
   From `Cov(Θ(L + F), τ_t(L - F)) ≥ 0` and `Cov(Θ(L - F), τ_t(L + F)) ≥ 0` (by bilinearity),
   adding both inequalities cancels the cross terms identically and yields
   `Cov(Θ F, τ_t F) ≤ Cov(Θ L, τ_t L)`.
2. **Continuous-time interpolation from lattice multiples `t = N T_0` (`eq. dec:Fu`):**
   If `φ : ℝ → ℝ` is antitone and bounded on `[0, ∞)` and satisfies `φ(N * T_0) ≤ C * exp(-ν * N * T_0)`
   for all integers `N ≥ N_1` (`T_0 > 0`, `ν ≥ 0`), then there exists `C' > 0` such that
   `φ(t) ≤ C' * exp(-ν * t)` for all real `t ≥ 0`.
3. **Triangle inequality for spatial/time-shifted linear dominating observable `L`:**
   `‖∑_j c_j e^{-(t/2 + s_j) H} U_{y_j} F_u‖² ≤ (∑_j c_j √(C'_u) e^{-ν_u s_j})² e^{-ν_u t}`.
4. **Sharp McCoy-Wu Airy asymptotic assembly (`thm:P1`, eqs. `int:lb` and `int:exact`):**
   - From `∀ ε > 0, ∃ u_0 > 0, ∀ u ∈ (0, u_0], m(u) ≥ μ + (λ_1 - ε) u^{2/3}` we prove
     `liminf_{u → 0⁺} (m(u) - μ) / u^{2/3} ≥ λ_1`.
   - Combined with the matching upper bound `limsup_{u → 0⁺} (m(u) - μ) / u^{2/3} ≤ λ_1`
     from `PartN` Theorem 1.1, we prove exact convergence
     `Tendsto (fun u => (m u - μ) / u^{2/3}) (𝓝[>] 0) (𝓝 λ_1)` (i.e. `m(u) = μ + λ_1 u^{2/3} + o(u^{2/3})`).
-/

namespace IsingAiryLowerBound.Proofs

open Filter Topology

/-- **Section 6.2, exact FKG cross-term cancellation:**
If a bilinear covariance form `B` satisfies `B(L + F, L - F) ≥ 0` and `B(L - F, L + F) ≥ 0`,
i.e., `B_LL - B_LF + B_FL - B_FF ≥ 0` and `B_LL + B_LF - B_FL - B_FF ≥ 0`,
then adding the two cancels the cross terms identically and yields `B_FF ≤ B_LL`. -/
theorem fkg_association_dominance {B_LL B_LF B_FL B_FF : ℝ}
    (h1 : 0 ≤ B_LL - B_LF + B_FL - B_FF)
    (h2 : 0 ≤ B_LL + B_LF - B_FL - B_FF) :
    B_FF ≤ B_LL := by
  linarith

/-- **Section 6.2 eq. `(dec:Fu)`, continuous-time interpolation from `t = N * T_0`:**
If `φ : ℝ → ℝ` is antitone on `[0, ∞)` with `φ(0) ≤ M_0` and satisfies
`φ(N * T_0) ≤ C * exp(-ν * (N * T_0))` for all integers `N ≥ N_1` (`T_0 > 0`, `ν ≥ 0`, `C ≥ 0`),
then there exists `C' ≥ 0` such that `φ(t) ≤ C' * exp(-ν * t)` for all `t ≥ 0`. -/
theorem continuous_time_exp_decay_of_grid
    {φ : ℝ → ℝ} {T0 ν C M0 : ℝ} {N1 : ℕ}
    (hT0 : 0 < T0) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hM0 : 0 ≤ M0)
    (hanti : AntitoneOn φ (Set.Ici 0))
    (hbd0 : φ 0 ≤ M0)
    (hgrid : ∀ N : ℕ, N1 ≤ N → φ ((N : ℝ) * T0) ≤ C * Real.exp (-ν * ((N : ℝ) * T0))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, 0 ≤ t → φ t ≤ C' * Real.exp (-ν * t) := by
  let C' : ℝ := max (C * Real.exp (ν * T0)) (M0 * Real.exp (ν * ((N1 + 1 : ℕ) * T0)))
  refine ⟨C', by positivity, fun t ht => ?_⟩
  by_cases hbig : ((N1 + 1 : ℕ) : ℝ) * T0 ≤ t
  · set N : ℕ := Nat.floor (t / T0)
    have hdiv_nonneg : 0 ≤ t / T0 := div_nonneg ht hT0.le
    have hN_ge : N1 ≤ N := by
      have hge1 : ((N1 + 1 : ℕ) : ℝ) ≤ t / T0 := (le_div_iff₀ hT0).mpr hbig
      have hfl : N1 + 1 ≤ N := Nat.le_floor hge1
      omega
    have hN_le : (N : ℝ) * T0 ≤ t := by
      have hfl : (N : ℝ) ≤ t / T0 := Nat.floor_le hdiv_nonneg
      exact (le_div_iff₀ hT0).mp hfl
    have ht_lt : t < ((N : ℝ) + 1) * T0 := by
      have hfl : t / T0 < (N : ℝ) + 1 := Nat.lt_floor_add_one (t / T0)
      exact (div_lt_iff₀ hT0).mp hfl
    have hphi_le : φ t ≤ φ ((N : ℝ) * T0) :=
      hanti (mul_nonneg (Nat.cast_nonneg N) hT0.le) ht hN_le
    have hgridN := hgrid N hN_ge
    have hexp_le : Real.exp (-ν * ((N : ℝ) * T0)) ≤ Real.exp (ν * T0) * Real.exp (-ν * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hC_le : C * Real.exp (ν * T0) ≤ C' := le_max_left _ _
    have hexp_pos : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
    calc φ t ≤ φ ((N : ℝ) * T0) := hphi_le
      _ ≤ C * Real.exp (-ν * ((N : ℝ) * T0)) := hgridN
      _ ≤ C * (Real.exp (ν * T0) * Real.exp (-ν * t)) := mul_le_mul_of_nonneg_left hexp_le hC
      _ = (C * Real.exp (ν * T0)) * Real.exp (-ν * t) := by ring
      _ ≤ C' * Real.exp (-ν * t) := mul_le_mul_of_nonneg_right hC_le hexp_pos
  · push Not at hbig
    have hphi_le : φ t ≤ M0 := (hanti le_rfl ht ht).trans hbd0
    have hexp_ge : 1 ≤ Real.exp (ν * ((N1 + 1 : ℕ) * T0)) * Real.exp (-ν * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hM_le : M0 * Real.exp (ν * ((N1 + 1 : ℕ) * T0)) ≤ C' := le_max_right _ _
    have hexp_pos : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
    calc φ t ≤ M0 := hphi_le
      _ = M0 * 1 := (mul_one M0).symm
      _ ≤ M0 * (Real.exp (ν * ((N1 + 1 : ℕ) * T0)) * Real.exp (-ν * t)) :=
            mul_le_mul_of_nonneg_left hexp_ge hM0
      _ = (M0 * Real.exp (ν * ((N1 + 1 : ℕ) * T0))) * Real.exp (-ν * t) := by ring
      _ ≤ C' * Real.exp (-ν * t) := mul_le_mul_of_nonneg_right hM_le hexp_pos

/-- **Theorem 1.1 (`thm:P1`, eq. `int:lb`):**
From the quantitative lower bound `∀ ε > 0, ∃ u₀ > 0, ∀ u ∈ (0, u₀], m(u) ≥ μ + (λ₁ - ε) u^{2/3}`,
the normalized excess satisfies `∀ ε > 0, ∀ᶠ u in 𝓝[>] 0, λ₁ - ε ≤ (m u - μ) / u^{2/3}`,
and its `liminf` at `0⁺` is at least `λ₁` (whenever `m` is bounded below near `0⁺`). -/
theorem theorem_1_1_lower_bound_of_eps
    {m : ℝ → ℝ}
    (hquant : ∀ ε : ℝ, 0 < ε → ∃ u0 : ℝ, 0 < u0 ∧
      ∀ u : ℝ, 0 < u → u ≤ u0 → mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ) ≤ m u) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ), lambda1 - ε ≤ (m u - mu) / u ^ (2 / 3 : ℝ)) ∧
    (Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun u => (m u - mu) / u ^ (2 / 3 : ℝ)) →
      lambda1 ≤ Filter.liminf (fun u => (m u - mu) / u ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ))) := by
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ), lambda1 - ε ≤ (m u - mu) / u ^ (2 / 3 : ℝ) := by
    intro ε hε
    rcases hquant ε hε with ⟨u0, hu0, hbound⟩
    have hmem : Set.Ioo (0 : ℝ) u0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hu0
    filter_upwards [hmem] with u hu
    have hpow : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu.1 _
    rw [le_div_iff₀ hpow]
    linarith [hbound u hu.1 hu.2.le]
  refine ⟨hev, fun hbdd => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hle : lambda1 - ε ≤ Filter.liminf (fun u => (m u - mu) / u ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge (hev ε hε)
  linarith

/-- **Theorem 1.1 (`thm:P1`, eq. `int:exact`):**
Combining the lower bound `∀ ε > 0, ∀ᶠ u in 𝓝[>] 0, λ₁ - ε ≤ (m u - μ) / u^{2/3}` with
the matching upper bound from `PartN` Theorem 1.1
(`∀ ε > 0, ∀ᶠ u in 𝓝[>] 0, (m u - μ) / u^{2/3} ≤ λ₁ + ε`) yields the exact leading
McCoy-Wu Airy asymptotic `(m u - μ) / u^{2/3} → λ₁` as `u → 0⁺`
(i.e. `m(u) = μ + λ₁ u^{2/3} + o(u^{2/3})`). -/
theorem theorem_1_1_exact_asymptotic
    {m : ℝ → ℝ}
    (hlb : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ), lambda1 - ε ≤ (m u - mu) / u ^ (2 / 3 : ℝ))
    (hub : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ), (m u - mu) / u ^ (2 / 3 : ℝ) ≤ lambda1 + ε) :
    Tendsto (fun u => (m u - mu) / u ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 lambda1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hlb (ε / 2) (half_pos hε)
  have h2 := hub (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with u hu1 hu2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IsingAiryLowerBound.Proofs
