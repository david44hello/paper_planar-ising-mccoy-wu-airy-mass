-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.AiryProperties
public import IsingAiryLowerBound.Proofs.AiryPositivity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Robin-Slice Airy Variational Lower Bound (Lemma 2.7(i))

Proves the self-contained analytic core of the paper's Lemma 2.7(i):
- **Case 1 (`ℓ̃ ≤ α² / 2`, `α ≥ 4`, `z₁ > 0`):** exact exponential tail boundary coefficient
  `α / 2 + (ℓ̃ - z₁) / (2 α) + 1 / (4 α²) < α`, proving the Robin-slice Airy lower bound
  `E_{α, ℓ̃}(φ) ≥ z₁` with **zero loss** directly from the half-line Airy variational principle.
- **Case 2 (`ℓ̃ > α² / 2`, `α ≥ 4`, `z₁ ≤ 4`):** exact 1D IMS identity
  `(φ')² = ((η₁ φ)')² + ((η₂ φ)')² - ((η₁')² + (η₂')²) φ²` whenever `η₁² + η₂² = 1`,
  yielding `E_{α, ℓ̃}(φ) ≥ z₁ - C α^{-4}`.
- **Exact Airy rescaling:** with `a_u = (2 M₀ κ u)^{-1/3}` and `α_u = κ a_u`,
  `1 / (κ a_u²) = 2 M₀ u a_u = (2 M₀)^{2/3} κ^{-1/3} u^{2/3}` and
  `z₁ / (κ a_u²) = λ₁ u^{2/3}` identically, while `α_u^{-4} = O(u^{4/3})` so
  `(1 / (κ a_u²)) * α_u^{-4} = O(u²)`.
- **Two-particle quadratic-form coordinate change:**
  `(1 / (2 κ)) (a² + b²) = (1 / (4 κ)) (a + b)² + (1 / κ) ((b - a) / 2)² ≥ (1 / κ) ((b - a) / 2)²`.
-/

namespace IsingAiryLowerBound.Proofs

/-- **Lemma 2.7(i), Case 1 (`ℓ̃ ≤ α² / 2`, `α ≥ 4`):**
Exact boundary-term inequality `α / 2 + (ℓ̃ - z₁) / (2 α) + 1 / (4 α²) < α` for `z₁ > 0`,
showing the exponential-tail extension yields the Robin-slice Airy bound with **zero loss**. -/
theorem airy_robin_case1_coeff_lt {α L z1 : ℝ}
    (hα : 4 ≤ α) (hL : L ≤ α ^ 2 / 2) (hz1 : 0 < z1) :
    α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2) < α := by
  have hα_pos : 0 < α := by linarith
  have h1 : (L - z1) / (2 * α) < α / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 : 1 / (4 * α ^ 2) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **Lemma 2.7(i), Case 1 deduction:**
Given the half-line Airy energy inequality on `(0, ∞)` applied to the exponential extension
`Φ(y) = φ(ℓ̃) exp(-α (y - ℓ̃))` (whose tail energy minus `z₁` times tail `L²`-norm equals
`(α / 2 + (ℓ̃ - z₁) / (2 α) + 1 / (4 α²)) * |φ(ℓ̃)|²`), the Robin-slice energy satisfies
`E_int + α * b² ≥ z₁` with zero loss. -/
theorem airy_robin_case1_lower_bound {α L z1 E_int b : ℝ}
    (hα : 4 ≤ α) (hL : L ≤ α ^ 2 / 2) (hz1 : 0 < z1)
    (hExt : E_int + (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2)) * b ^ 2 ≥ z1) :
    E_int + α * b ^ 2 ≥ z1 := by
  have hcoeff := airy_robin_case1_coeff_lt hα hL hz1
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith

/-- **Lemma 2.7(i), Case 2 exact 1D IMS pointwise identity:**
If `η₁² + η₂² = 1` and `η₁ * η₁' + η₂ * η₂' = 0` (obtained by differentiating `η₁² + η₂² = 1`),
then `(φ')² = (η₁' φ + η₁ φ')² + (η₂' φ + η₂ φ')² - ((η₁')² + (η₂')²) φ²`. -/
theorem ims_1d_pointwise {η₁ η₂ dη₁ dη₂ φ dφ : ℝ}
    (hsum : η₁ ^ 2 + η₂ ^ 2 = 1) (hderiv : η₁ * dη₁ + η₂ * dη₂ = 0) :
    dφ ^ 2 = (dη₁ * φ + η₁ * dφ) ^ 2 + (dη₂ * φ + η₂ * dφ) ^ 2 -
      (dη₁ ^ 2 + dη₂ ^ 2) * φ ^ 2 := by
  symm
  calc (dη₁ * φ + η₁ * dφ) ^ 2 + (dη₂ * φ + η₂ * dφ) ^ 2 - (dη₁ ^ 2 + dη₂ ^ 2) * φ ^ 2
      = (η₁ ^ 2 + η₂ ^ 2) * dφ ^ 2 + 2 * (η₁ * dη₁ + η₂ * dη₂) * φ * dφ := by ring
    _ = 1 * dφ ^ 2 + 2 * 0 * φ * dφ := by rw [hsum, hderiv]
    _ = dφ ^ 2 := by ring

/-- **Lemma 2.7(i), Case 2 deduction:**
Combining the `η₁ φ` Airy bound `E₁ ≥ z₁ * n₁`, the `η₂ φ` potential floor
`E₂ ≥ (α² / 4) * n₂` with `α ≥ 4` and `z₁ ≤ 4`, normalization `n₁ + n₂ = 1`, and
the IMS error `-C * α^{-4}`, yields `E ≥ z₁ - C * α^{-4}`. -/
theorem airy_robin_case2_lower_bound {α z1 E E₁ E₂ n₁ n₂ C : ℝ}
    (hα : 4 ≤ α) (hz1 : z1 ≤ 4) (hn₂ : 0 ≤ n₂) (hnorm : n₁ + n₂ = 1)
    (hIMS : E ≥ E₁ + E₂ - C * α ^ (-(4 : ℝ)))
    (hE₁ : E₁ ≥ z1 * n₁) (hE₂ : E₂ ≥ (α ^ 2 / 4) * n₂) :
    E ≥ z1 - C * α ^ (-(4 : ℝ)) := by
  have hα2 : z1 ≤ α ^ 2 / 4 := by nlinarith
  have hE₂' : E₂ ≥ z1 * n₂ := by nlinarith
  nlinarith

/-- **Lemma 2.7(i), exact Airy rescaling identities:**
With `a_u = (2 M₀ κ u)^{-1/3}` and `u > 0`:
1. `1 / (κ * a_u^2) = (2 * M₀)^{2/3} * κ^{-1/3} * u^{2/3}`
2. `2 * M₀ * u * a_u = (2 * M₀)^{2/3} * κ^{-1/3} * u^{2/3}`
3. `airyFirstZero / (κ * a_u^2) = lambda1 * u^{2/3}`. -/
theorem airy_rescaling_identities {u : ℝ} (hu : 0 < u) :
    let a_u := (2 * M0 * kappa * u) ^ (-(1 / 3 : ℝ))
    (1 / (kappa * a_u ^ 2) = (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ)) ∧
    (2 * M0 * u * a_u = (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ)) ∧
    (airyFirstZero / (kappa * a_u ^ 2) = lambda1 * u ^ (2 / 3 : ℝ)) := by
  intro a_u
  have hM0 : 0 < M0 := by unfold M0; positivity
  have h2M0 : 0 < 2 * M0 := by positivity
  have hκ : 0 < kappa := by unfold kappa; norm_num
  have hprod : 0 < 2 * M0 * kappa * u := by positivity
  have ha_sq : a_u ^ 2 = (2 * M0 * kappa * u) ^ (-(2 / 3 : ℝ)) := by
    dsimp [a_u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod.le]
    congr 1; norm_num
  have h1 : 1 / (kappa * a_u ^ 2) =
      (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by
    rw [ha_sq, one_div, mul_inv, ← Real.rpow_neg hprod.le, neg_neg]
    rw [Real.mul_rpow (by positivity) hu.le, Real.mul_rpow h2M0.le hκ.le]
    have hκinv : kappa⁻¹ * kappa ^ (2 / 3 : ℝ) = kappa ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; congr 1; norm_num
    calc kappa⁻¹ * ((2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (2 / 3 : ℝ) * u ^ (2 / 3 : ℝ))
        = (2 * M0) ^ (2 / 3 : ℝ) * (kappa⁻¹ * kappa ^ (2 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by ring
      _ = (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by rw [hκinv]
  have h2 : 2 * M0 * u * a_u =
      (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by
    dsimp [a_u]
    rw [Real.mul_rpow (by positivity) hu.le, Real.mul_rpow h2M0.le hκ.le]
    have hMpow : 2 * M0 * (2 * M0) ^ (-(1 / 3 : ℝ)) = (2 * M0) ^ (2 / 3 : ℝ) := by
      rw [show (2 * M0) * (2 * M0) ^ (-(1 / 3 : ℝ)) =
        (2 * M0) ^ (1 : ℝ) * (2 * M0) ^ (-(1 / 3 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add h2M0]; congr 1; norm_num
    have hupow : u * u ^ (-(1 / 3 : ℝ)) = u ^ (2 / 3 : ℝ) := by
      rw [show u * u ^ (-(1 / 3 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(1 / 3 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hu]; congr 1; norm_num
    calc 2 * M0 * u * ((2 * M0) ^ (-(1 / 3 : ℝ)) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (-(1 / 3 : ℝ)))
        = (2 * M0 * (2 * M0) ^ (-(1 / 3 : ℝ))) * kappa ^ (-(1 / 3 : ℝ)) *
            (u * u ^ (-(1 / 3 : ℝ))) := by ring
      _ = (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by
            rw [hMpow, hupow]
  have h3 : airyFirstZero / (kappa * a_u ^ 2) = lambda1 * u ^ (2 / 3 : ℝ) := by
    unfold lambda1
    rw [div_eq_mul_one_div, h1]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Lemma 2.7(i), two-particle kinetic energy coordinate change:**
In center-of-mass and relative coordinates `s = (y₁ + y₂) / 2`, `y = y₂ - y₁`,
`(1 / (2 κ)) (d₁² + d₂²) = (1 / (4 κ)) (d₁ + d₂)² + (1 / κ) ((d₂ - d₁) / 2)² ≥ (1 / κ) ((d₂ - d₁) / 2)²`. -/
theorem kinetic_cm_relative_ge {κ d₁ d₂ : ℝ} (hκ : 0 < κ) :
    (1 / κ) * ((d₂ - d₁) / 2) ^ 2 ≤ (1 / (2 * κ)) * (d₁ ^ 2 + d₂ ^ 2) := by
  have heq : (1 / (2 * κ)) * (d₁ ^ 2 + d₂ ^ 2) - (1 / κ) * ((d₂ - d₁) / 2) ^ 2 =
      (1 / (4 * κ)) * (d₁ + d₂) ^ 2 := by
    field_simp [hκ.ne']
    ring
  have hnn : 0 ≤ (1 / (4 * κ)) * (d₁ + d₂) ^ 2 := by positivity
  linarith

/-- **Lemma 2.7(i), elementary relativistic dispersion lower bound:**
For all `x ≥ 0`, `2 / (1 + √(1 + x)) ≥ 1 - x / 4`, hence
`√(1 + x) ≥ 1 + (1 - x / 4) * (x / 2)`. -/
theorem sqrt_one_add_lower_bound {x : ℝ} (hx : 0 ≤ x) :
    1 + (1 - x / 4) * (x / 2) ≤ Real.sqrt (1 + x) := by
  have hsq : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hpos : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
  by_cases h1 : 1 + (1 - x / 4) * (x / 2) ≤ 0
  · linarith
  · push_neg at h1
    have hx8 : x < 8 := by nlinarith
    have hdiff : (1 + (1 - x / 4) * (x / 2)) ^ 2 ≤ 1 + x := by
      have hid : 1 + x - (1 + (1 - x / 4) * (x / 2)) ^ 2 = x ^ 3 * (8 - x) / 64 := by ring
      have hpos3 : 0 ≤ x ^ 3 * (8 - x) / 64 := by positivity
      linarith
    nlinarith

/-- **Airy Dirichlet Rayleigh–Ritz lower bound on `[0, L]` (`0 < L ≤ z₁`) via Picone's identity:**
For every `0 < L ≤ airyFirstZero` and every `C¹` function `φ` on `[0, L]` with `φ 0 = 0` and
`φ L = 0`,
`airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤ ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)`. -/
theorem airy_dirichlet_picone_le {L : ℝ} (hL0 : 0 < L) (hLz : L ≤ airyFirstZero)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hcont_φ' : ContinuousOn φ' (Set.Icc (0 : ℝ) L)) :
    airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2) := by
  have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) L) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hint_φ2 : IntervalIntegrable (fun y => φ y ^ 2) MeasureTheory.volume 0 L :=
    (hcont_φ.pow 2).intervalIntegrable_of_Icc hL0.le
  have hint_E : IntervalIntegrable (fun y => φ' y ^ 2 + y * φ y ^ 2) MeasureTheory.volume 0 L :=
    ((hcont_φ'.pow 2).add (continuousOn_id.mul (hcont_φ.pow 2))).intervalIntegrable_of_Icc hL0.le
  have hφ2_nn : 0 ≤ ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
    intervalIntegral.integral_nonneg hL0.le fun y _ => sq_nonneg _
  have hopen : IsOpen {t : ℝ | 0 < airyAi t} := isOpen_lt continuous_const continuous_airyAi
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 airyAi_zero_pos
  have hstep : ∀ ε : ℝ, 0 < ε → ε < min airyFirstZero δ →
      (airyFirstZero - ε) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2) := by
    intro ε hε_pos hε_lt
    have hε_z : ε < airyFirstZero := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_δ : ε < δ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    let u : ℝ → ℝ := fun y => airyAi (y - airyFirstZero + ε)
    let u' : ℝ → ℝ := fun y => airyAi' (y - airyFirstZero + ε)
    let V : ℝ → ℝ := fun y => y - airyFirstZero + ε
    have hu_pos : ∀ y ∈ Set.Icc (0 : ℝ) L, 0 < u y := by
      intro y hy
      dsimp only [u]
      by_cases hle0 : y - airyFirstZero + ε ≤ 0
      · have harg : y - airyFirstZero + ε = -(airyFirstZero - ε - y) := by ring
        rw [harg]
        exact airyAi_neg_pos_of_lt_airyFirstZero (by linarith) (by linarith [hy.1])
      · push Not at hle0
        have hlt_δ : dist (y - airyFirstZero + ε) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hle0]
          linarith [hy.2]
        exact hδ_ball hlt_δ
    have hu_d : ∀ y ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' y) y := fun y _ => by
      have hlin : HasDerivAt (fun t : ℝ => t - airyFirstZero + ε) 1 y :=
        ((hasDerivAt_id y).sub_const airyFirstZero).add_const ε
      simpa [u, u', Function.comp_def, mul_one] using
        (hasDerivAt_airyAi (y - airyFirstZero + ε)).comp y hlin
    have hu'_d : ∀ y ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (V y * u y) y := fun y _ => by
      have hlin : HasDerivAt (fun t : ℝ => t - airyFirstZero + ε) 1 y :=
        ((hasDerivAt_id y).sub_const airyFirstZero).add_const ε
      simpa [u, u', V, Function.comp_def, mul_one] using
        (hasDerivAt_airyAi' (y - airyFirstZero + ε)).comp y hlin
    have hpic : 0 ≤ ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2) :=
      picone_nonneg hL0.le hu_pos hu_d hu'_d hφ hφ0 hφL
        ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
        hcont_φ'
        (continuous_airyAi'.comp ((continuous_id.sub continuous_const).add continuous_const)).continuousOn
    have hrew : (fun y => φ' y ^ 2 + V y * φ y ^ 2) =
        fun y => (φ' y ^ 2 + y * φ y ^ 2) - (airyFirstZero - ε) * φ y ^ 2 := by
      funext y; dsimp only [V]; ring
    rw [hrew, intervalIntegral.integral_sub hint_E (hint_φ2.const_mul _),
      intervalIntegral.integral_const_mul] at hpic
    linarith
  by_contra hlt
  push Not at hlt
  set gap : ℝ := airyFirstZero * (∫ y in (0 : ℝ)..L, φ y ^ 2) -
    ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  have hmin_pos : 0 < min airyFirstZero δ := lt_min airyFirstZero_pos hδ_pos
  by_cases hI0 : ∫ y in (0 : ℝ)..L, φ y ^ 2 = 0
  · have hε_ex := hstep (min airyFirstZero δ / 2) (half_pos hmin_pos) (half_lt_self hmin_pos)
    rw [hI0, mul_zero] at hε_ex hlt
    linarith
  · have hI_pos : 0 < ∫ y in (0 : ℝ)..L, φ y ^ 2 := lt_of_le_of_ne hφ2_nn (Ne.symm hI0)
    let ε : ℝ := min (min airyFirstZero δ / 2) (gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2))
    have hε_pos : 0 < ε := lt_min (half_pos hmin_pos) (by positivity)
    have hε_lt : ε < min airyFirstZero δ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hmin_pos)
    have hε_small : ε * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤ gap / 2 := by
      have hle : ε ≤ gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2) := min_le_right _ _
      calc ε * ∫ y in (0 : ℝ)..L, φ y ^ 2
          ≤ (gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2)) * ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
            mul_le_mul_of_nonneg_right hle hI_pos.le
        _ = gap / 2 := by field_simp [ne_of_gt hI_pos]
    have hbound := hstep ε hε_pos hε_lt
    dsimp only [gap] at hε_small hgap_pos
    linarith

/-- **Lemma 2.7(i), Case 1 exact exponential-tail integral on `(L, ∞)`:**
For `α > 0` and `Φ(y) = b * exp(-α (y - L))`, the improper tail integral satisfies
`∫ y in Set.Ioi L, ((deriv Φ y)^2 + (y - z₁) * (Φ y)^2) = (α / 2 + (L - z₁) / (2 α) + 1 / (4 α²)) * b²`. -/
theorem airy_case1_tail_integral_eq {α L z1 b : ℝ} (hα : 0 < α) :
    let Φ : ℝ → ℝ := fun y => b * Real.exp (-(α * (y - L)))
    ∫ y in Set.Ioi L, ((deriv Φ y) ^ 2 + (y - z1) * (Φ y) ^ 2) =
      (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2)) * b ^ 2 := by
  intro Φ
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (-(α * b) * Real.exp (-(α * (y - L)))) y := fun y => by
    have h1 : HasDerivAt (fun t : ℝ => -(α * (t - L))) (-α) y := by
      have ha : HasDerivAt (fun t : ℝ => t - L) 1 y := (hasDerivAt_id y).sub_const L
      simpa [mul_one] using (ha.const_mul α).fun_neg
    have h2 := (Real.hasDerivAt_exp (-(α * (y - L)))).comp y h1
    refine (h2.const_mul b).congr_deriv ?_
    ring
  have hintegrand_eq : ∀ y : ℝ,
      (deriv Φ y) ^ 2 + (y - z1) * (Φ y) ^ 2 =
        b ^ 2 * (α ^ 2 + (y - z1)) * Real.exp (-(2 * α * (y - L))) := fun y => by
    rw [(hΦ_deriv y).deriv]
    dsimp only [Φ]
    have hexp2 : Real.exp (-(α * (y - L))) ^ 2 = Real.exp (-(2 * α * (y - L))) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (-(α * b) * Real.exp (-(α * (y - L)))) ^ 2 + (y - z1) * (b * Real.exp (-(α * (y - L)))) ^ 2
        = b ^ 2 * (α ^ 2 + (y - z1)) * Real.exp (-(α * (y - L))) ^ 2 := by ring
      _ = b ^ 2 * (α ^ 2 + (y - z1)) * Real.exp (-(2 * α * (y - L))) := by rw [hexp2]
  simp_rw [hintegrand_eq]
  let F : ℝ → ℝ := fun y =>
    -(b ^ 2 * (α / 2 + (y - z1) / (2 * α) + 1 / (4 * α ^ 2)) * Real.exp (-(2 * α * (y - L))))
  let f : ℝ → ℝ := fun y => b ^ 2 * (α ^ 2 + (y - z1)) * Real.exp (-(2 * α * (y - L)))
  have hF_deriv : ∀ y ∈ Set.Ioi L, HasDerivAt F (f y) y := fun y _ => by
    have h1 : HasDerivAt (fun t : ℝ => α / 2 + (t - z1) / (2 * α) + 1 / (4 * α ^ 2))
        (1 / (2 * α)) y := by
      have ha : HasDerivAt (fun t : ℝ => (t - z1) / (2 * α)) (1 / (2 * α)) y :=
        ((hasDerivAt_id y).sub_const z1).div_const (2 * α)
      simpa using (ha.const_add (α / 2)).add_const (1 / (4 * α ^ 2))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * α * (t - L))))
        (-(2 * α) * Real.exp (-(2 * α * (y - L)))) y := by
      have he : HasDerivAt (fun t : ℝ => -(2 * α * (t - L))) (-(2 * α)) y := by
        have ha : HasDerivAt (fun t : ℝ => t - L) 1 y := (hasDerivAt_id y).sub_const L
        simpa [mul_one] using (ha.const_mul (2 * α)).fun_neg
      refine ((Real.hasDerivAt_exp (-(2 * α * (y - L)))).comp y he).congr_deriv ?_
      ring
    have hprod := ((h1.const_mul (b ^ 2)).mul h2).neg
    refine hprod.congr_deriv ?_
    dsimp only [f]
    field_simp [ne_of_gt hα]
    ring
  have hF_cont : ContinuousAt F L := by
    have h1 : Continuous (fun t : ℝ => α / 2 + (t - z1) / (2 * α) + 1 / (4 * α ^ 2)) :=
      (continuous_const.add ((continuous_id.sub continuous_const).div_const _)).add continuous_const
    have h2 : Continuous (fun t : ℝ => Real.exp (-(2 * α * (t - L)))) :=
      Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
    exact ((continuous_const.mul h1).mul h2).neg.continuousAt
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h2α : 0 < 2 * α := by positivity
    have hlin : Filter.Tendsto (fun y : ℝ => 2 * α * (y - L)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop h2α
    have hexp0 : Filter.Tendsto (fun y : ℝ => Real.exp (-(2 * α * (y - L)))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hmul0 : Filter.Tendsto (fun y : ℝ => (2 * α * (y - L)) * Real.exp (-(2 * α * (y - L))))
        Filter.atTop (nhds 0) := by
      have hstd := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
      simpa [Function.comp_def, pow_one] using hstd
    have hrew : F = fun y =>
        -(b ^ 2 * (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2))) * Real.exp (-(2 * α * (y - L))) -
        (b ^ 2 / (4 * α ^ 2)) * ((2 * α * (y - L)) * Real.exp (-(2 * α * (y - L)))) := by
      funext y; dsimp only [F]; field_simp [ne_of_gt hα]; ring
    rw [hrew]
    have hlim1 : Filter.Tendsto
        (fun y : ℝ => -(b ^ 2 * (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2))) *
          Real.exp (-(2 * α * (y - L)))) Filter.atTop (nhds 0) := by
      have h := hexp0.const_mul (-(b ^ 2 * (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2))))
      rwa [mul_zero] at h
    have hlim2 : Filter.Tendsto
        (fun y : ℝ => (b ^ 2 / (4 * α ^ 2)) *
          ((2 * α * (y - L)) * Real.exp (-(2 * α * (y - L))))) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hmul0.const_mul (b ^ 2 / (4 * α ^ 2))
    simpa [sub_zero] using hlim1.sub hlim2
  have hexp_int : ∀ c : ℝ, 0 < c →
      MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-(c * (y - L))))
        (Set.Ioi L) MeasureTheory.volume := by
    intro c hc
    let E : ℝ → ℝ := fun y => -(1 / c) * Real.exp (-(c * (y - L)))
    have hEc : ContinuousAt E L :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).neg))).continuousAt
    have hEd : ∀ y ∈ Set.Ioi L, HasDerivAt E (Real.exp (-(c * (y - L)))) y := fun y _ => by
      have ha : HasDerivAt (fun t : ℝ => t - L) 1 y := (hasDerivAt_id y).sub_const L
      have he : HasDerivAt (fun t : ℝ => -(c * (t - L))) (-c) y := by
        simpa [mul_one] using (ha.const_mul c).fun_neg
      refine (((Real.hasDerivAt_exp (-(c * (y - L)))).comp y he).const_mul (-(1 / c))).congr_deriv ?_
      field_simp [ne_of_gt hc]
    have hEt : Filter.Tendsto E Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun y : ℝ => c * (y - L)) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc
      have h0 : Filter.Tendsto (fun y : ℝ => Real.exp (-(c * (y - L)))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa [E, mul_zero] using h0.const_mul (-(1 / c))
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hEc.continuousWithinAt hEd
      (fun y _ => (Real.exp_pos _).le) hEt
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi L) MeasureTheory.volume := by
    let g₁ : ℝ → ℝ := fun y => b ^ 2 * (α ^ 2 + (L - z1)) * Real.exp (-(2 * α * (y - L)))
    let g₂ : ℝ → ℝ := fun y => b ^ 2 * (y - L) * Real.exp (-(2 * α * (y - L)))
    have hf_eq : f = fun y => g₁ y + g₂ y := by funext y; dsimp only [f, g₁, g₂]; ring
    rw [hf_eq]
    have hg1 : MeasureTheory.IntegrableOn g₁ (Set.Ioi L) MeasureTheory.volume :=
      (hexp_int (2 * α) (by positivity)).const_mul (b ^ 2 * (α ^ 2 + (L - z1)))
    have hg2 : MeasureTheory.IntegrableOn g₂ (Set.Ioi L) MeasureTheory.volume := by
      have hdom : MeasureTheory.IntegrableOn
          (fun y : ℝ => (b ^ 2 / α) * Real.exp (-(α * (y - L))))
          (Set.Ioi L) MeasureTheory.volume :=
        (hexp_int α hα).const_mul (b ^ 2 / α)
      have hg2_cont : Continuous g₂ :=
        (continuous_const.mul (continuous_id.sub continuous_const)).mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
      refine hdom.mono' hg2_cont.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hyL : 0 < y - L := sub_pos.mpr hy
      have hg2_nn : 0 ≤ g₂ y := by dsimp only [g₂]; positivity
      rw [Real.norm_of_nonneg hg2_nn]
      have hle_exp : α * (y - L) ≤ Real.exp (α * (y - L)) := by
        linarith [Real.add_one_le_exp (α * (y - L))]
      have hsplit : Real.exp (-(2 * α * (y - L))) =
          Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : (y - L) * Real.exp (-(α * (y - L))) ≤ 1 / α := by
        have h1 : α * (y - L) * Real.exp (-(α * (y - L))) ≤ 1 := by
          calc α * (y - L) * Real.exp (-(α * (y - L)))
              ≤ Real.exp (α * (y - L)) * Real.exp (-(α * (y - L))) :=
                mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [le_div_iff₀ hα]; linarith
      dsimp only [g₂]
      rw [hsplit]
      calc b ^ 2 * (y - L) * (Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L))))
          = b ^ 2 * ((y - L) * Real.exp (-(α * (y - L)))) * Real.exp (-(α * (y - L))) := by ring
        _ ≤ b ^ 2 * (1 / α) * Real.exp (-(α * (y - L))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (sq_nonneg b)) (Real.exp_pos _).le
        _ = (b ^ 2 / α) * Real.exp (-(α * (y - L))) := by ring
    exact hg1.add hg2
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont.continuousWithinAt
    hF_deriv hf_int hF_tendsto
  change ∫ y in Set.Ioi L, f y = _
  rw [hint]
  dsimp only [F]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg]
  ring

/-- **Lemma 2.7(i), Case 2 exact 1D integral IMS localization identity:**
For any `a ≤ b` and `C¹` functions `η₁, η₂, φ` on `[a, b]` with `η₁² + η₂² = 1` on `[a, b]`,
`∫ x in a..b, (φ' x)^2 = ∫ x in a..b, (η₁' x * φ x + η₁ x * φ' x)^2 + ∫ x in a..b, (η₂' x * φ x + η₂ x * φ' x)^2 - ∫ x in a..b, ((η₁' x)^2 + (η₂' x)^2) * (φ x)^2`. -/
theorem ims_1d_integral_identity {a b : ℝ} (hab : a ≤ b)
    {η₁ η₁' η₂ η₂' φ φ' : ℝ → ℝ}
    (hsum : ∀ x ∈ Set.Icc a b, η₁ x ^ 2 + η₂ x ^ 2 = 1)
    (hη₁ : ∀ x ∈ Set.Icc a b, HasDerivAt η₁ (η₁' x) x)
    (hη₂ : ∀ x ∈ Set.Icc a b, HasDerivAt η₂ (η₂' x) x)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hcη₁' : ContinuousOn η₁' (Set.Icc a b))
    (hcη₂' : ContinuousOn η₂' (Set.Icc a b))
    (hcφ' : ContinuousOn φ' (Set.Icc a b)) :
    ∫ x in a..b, φ' x ^ 2 =
      (∫ x in a..b, (η₁' x * φ x + η₁ x * φ' x) ^ 2) +
      (∫ x in a..b, (η₂' x * φ x + η₂ x * φ' x) ^ 2) -
      (∫ x in a..b, (η₁' x ^ 2 + η₂' x ^ 2) * φ x ^ 2) := by
  have hcη₁ : ContinuousOn η₁ (Set.Icc a b) := fun x hx => (hη₁ x hx).continuousAt.continuousWithinAt
  have hcη₂ : ContinuousOn η₂ (Set.Icc a b) := fun x hx => (hη₂ x hx).continuousAt.continuousWithinAt
  have hcφ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun x => (η₁' x * φ x + η₁ x * φ' x) ^ 2) MeasureTheory.volume a b :=
    (((hcη₁'.mul hcφ).add (hcη₁.mul hcφ')).pow 2).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x => (η₂' x * φ x + η₂ x * φ' x) ^ 2) MeasureTheory.volume a b :=
    (((hcη₂'.mul hcφ).add (hcη₂.mul hcφ')).pow 2).intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable (fun x => (η₁' x ^ 2 + η₂' x ^ 2) * φ x ^ 2) MeasureTheory.volume a b :=
    (((hcη₁'.pow 2).add (hcη₂'.pow 2)).mul (hcφ.pow 2)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_sub (hi1.add hi2) hi3]
  have hpt : ∀ x ∈ Set.Ioo a b,
      φ' x ^ 2 = (η₁' x * φ x + η₁ x * φ' x) ^ 2 + (η₂' x * φ x + η₂ x * φ' x) ^ 2 -
        (η₁' x ^ 2 + η₂' x ^ 2) * φ x ^ 2 := by
    intro x hx
    have hxcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hd1 : HasDerivAt (fun t => η₁ t ^ 2 + η₂ t ^ 2)
        (2 * η₁ x * η₁' x + 2 * η₂ x * η₂' x) x := by
      have ha : HasDerivAt (fun t => η₁ t ^ 2) (2 * η₁ x * η₁' x) x := by
        refine ((hη₁ x hxcc).pow 2).congr_deriv ?_; simp [mul_comm, mul_assoc]
      have hb : HasDerivAt (fun t => η₂ t ^ 2) (2 * η₂ x * η₂' x) x := by
        refine ((hη₂ x hxcc).pow 2).congr_deriv ?_; simp [mul_comm, mul_assoc]
      exact ha.add hb
    have hd0 : HasDerivAt (fun t => η₁ t ^ 2 + η₂ t ^ 2) 0 x := by
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hsum t ⟨ht.1.le, ht.2.le⟩
    have hderiv0 : η₁ x * η₁' x + η₂ x * η₂' x = 0 := by
      have heq := hd1.unique hd0
      linarith
    exact ims_1d_pointwise (hsum x hxcc) hderiv0
  refine intervalIntegral.integral_congr_ae ?_
  have hne_b : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne_b] with x hxb hx_uIoc
  rw [Set.uIoc_of_le hab] at hx_uIoc
  exact hpt x ⟨hx_uIoc.1, lt_of_le_of_ne hx_uIoc.2 hxb⟩

/-! ### Unconditional Airy Dirichlet and Robin-Slice Lower Bounds (Full Lemma 2.7(i)) -/

/-- General Picone boundary inequality on `[a, b]` without requiring endpoint vanishing:
if `u > 0` solves `u'' = V u` on `[a, b]`, then
`(u' b / u b) * φ b ^ 2 - (u' a / u a) * φ a ^ 2 ≤ ∫ x in a..b, (φ' x ^ 2 + V x * φ x ^ 2)`. -/
theorem picone_ge_sub {a b : ℝ} (hab : a ≤ b)
    {u u' V φ φ' : ℝ → ℝ}
    (hu_pos : ∀ x ∈ Set.Icc a b, 0 < u x)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (V x * u x) x)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hcont_V : ContinuousOn V (Set.Icc a b))
    (hcont_φ' : ContinuousOn φ' (Set.Icc a b))
    (hcont_u' : ContinuousOn u' (Set.Icc a b)) :
    (u' b / u b) * φ b ^ 2 - (u' a / u a) * φ a ^ 2 ≤
      ∫ x in a..b, (φ' x ^ 2 + V x * φ x ^ 2) := by
  let F : ℝ → ℝ := fun x => (u' x / u x) * φ x ^ 2
  let G : ℝ → ℝ := fun x =>
    φ' x ^ 2 + V x * φ x ^ 2 - (φ' x - (u' x / u x) * φ x) ^ 2
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (G x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hux : u x ≠ 0 := ne_of_gt (hu_pos x hx)
    have hq : HasDerivAt (fun t => u' t / u t)
        ((V x * u x * u x - u' x * u' x) / (u x) ^ 2) x :=
      (hu' x hx).div (hu x hx) hux
    have hφ2 : HasDerivAt (fun t => φ t ^ 2) (2 * φ x * φ' x) x := by
      refine ((hφ x hx).pow 2).congr_deriv ?_
      simp [mul_comm]
    refine (hq.mul hφ2).congr_deriv ?_
    simp only [G]
    field_simp [hux]
    ring
  have hcont_u : ContinuousOn u (Set.Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hcont_φ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hcont_G : ContinuousOn G (Set.Icc a b) := by
    have hq : ContinuousOn (fun x => u' x / u x) (Set.Icc a b) :=
      hcont_u'.div hcont_u (fun x hx => ne_of_gt (hu_pos x hx))
    exact ((hcont_φ'.pow 2).add (hcont_V.mul (hcont_φ.pow 2))).sub
      ((hcont_φ'.sub (hq.mul hcont_φ)).pow 2)
  have hcont_rhs : ContinuousOn (fun x => φ' x ^ 2 + V x * φ x ^ 2) (Set.Icc a b) :=
    (hcont_φ'.pow 2).add (hcont_V.mul (hcont_φ.pow 2))
  have hftc : ∫ x in a..b, G x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_G.intervalIntegrable_of_Icc hab)
  have hle : ∫ x in a..b, G x ≤ ∫ x in a..b, (φ' x ^ 2 + V x * φ x ^ 2) := by
    refine intervalIntegral.integral_mono_on hab
      (hcont_G.intervalIntegrable_of_Icc hab) (hcont_rhs.intervalIntegrable_of_Icc hab) ?_
    intro x _
    simp only [G]
    nlinarith [sq_nonneg (φ' x - u' x / u x * φ x)]
  dsimp only [F] at hftc
  linarith

/-- **Unconditional Airy Dirichlet Rayleigh–Ritz lower bound on `[0, L]` for ALL `L > 0`:**
Removes the `L ≤ z₁` cap completely using `airyAi_pos_of_gt_neg_airyFirstZero`. -/
theorem airy_dirichlet_picone_all {L : ℝ} (hL0 : 0 < L)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hcont_φ' : ContinuousOn φ' (Set.Icc (0 : ℝ) L)) :
    airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2) := by
  have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) L) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hint_φ2 : IntervalIntegrable (fun y => φ y ^ 2) MeasureTheory.volume 0 L :=
    (hcont_φ.pow 2).intervalIntegrable_of_Icc hL0.le
  have hint_E : IntervalIntegrable (fun y => φ' y ^ 2 + y * φ y ^ 2) MeasureTheory.volume 0 L :=
    ((hcont_φ'.pow 2).add (continuousOn_id.mul (hcont_φ.pow 2))).intervalIntegrable_of_Icc hL0.le
  have hφ2_nn : 0 ≤ ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
    intervalIntegral.integral_nonneg hL0.le fun y _ => sq_nonneg _
  have hstep : ∀ ε : ℝ, 0 < ε → ε < airyFirstZero →
      (airyFirstZero - ε) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2) := by
    intro ε hε_pos _
    let u : ℝ → ℝ := fun y => airyAi (y - airyFirstZero + ε)
    let u' : ℝ → ℝ := fun y => airyAi' (y - airyFirstZero + ε)
    let V : ℝ → ℝ := fun y => y - airyFirstZero + ε
    have hu_pos : ∀ y ∈ Set.Icc (0 : ℝ) L, 0 < u y := fun y hy =>
      airyAi_pos_of_gt_neg_airyFirstZero (by linarith [hy.1])
    have hu_d : ∀ y ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' y) y := fun y _ => by
      have hlin : HasDerivAt (fun t : ℝ => t - airyFirstZero + ε) 1 y :=
        ((hasDerivAt_id y).sub_const airyFirstZero).add_const ε
      simpa [u, u', Function.comp_def, mul_one] using
        (hasDerivAt_airyAi (y - airyFirstZero + ε)).comp y hlin
    have hu'_d : ∀ y ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (V y * u y) y := fun y _ => by
      have hlin : HasDerivAt (fun t : ℝ => t - airyFirstZero + ε) 1 y :=
        ((hasDerivAt_id y).sub_const airyFirstZero).add_const ε
      simpa [u, u', V, Function.comp_def, mul_one] using
        (hasDerivAt_airyAi' (y - airyFirstZero + ε)).comp y hlin
    have hpic : 0 ≤ ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2) :=
      picone_nonneg hL0.le hu_pos hu_d hu'_d hφ hφ0 hφL
        ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
        hcont_φ'
        (continuous_airyAi'.comp ((continuous_id.sub continuous_const).add continuous_const)).continuousOn
    have hrew : (fun y => φ' y ^ 2 + V y * φ y ^ 2) =
        fun y => (φ' y ^ 2 + y * φ y ^ 2) - (airyFirstZero - ε) * φ y ^ 2 := by
      funext y; dsimp only [V]; ring
    rw [hrew, intervalIntegral.integral_sub hint_E (hint_φ2.const_mul _),
      intervalIntegral.integral_const_mul] at hpic
    linarith
  by_contra hlt
  push Not at hlt
  set gap : ℝ := airyFirstZero * (∫ y in (0 : ℝ)..L, φ y ^ 2) -
    ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  by_cases hI0 : ∫ y in (0 : ℝ)..L, φ y ^ 2 = 0
  · have hε_ex := hstep (airyFirstZero / 2) (half_pos airyFirstZero_pos) (half_lt_self airyFirstZero_pos)
    rw [hI0, mul_zero] at hε_ex hlt
    linarith
  · have hI_pos : 0 < ∫ y in (0 : ℝ)..L, φ y ^ 2 := lt_of_le_of_ne hφ2_nn (Ne.symm hI0)
    let ε : ℝ := min (airyFirstZero / 2) (gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2))
    have hε_pos : 0 < ε := lt_min (half_pos airyFirstZero_pos) (by positivity)
    have hε_lt : ε < airyFirstZero :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self airyFirstZero_pos)
    have hε_small : ε * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤ gap / 2 := by
      have hle : ε ≤ gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2) := min_le_right _ _
      calc ε * ∫ y in (0 : ℝ)..L, φ y ^ 2
          ≤ (gap / (2 * ∫ y in (0 : ℝ)..L, φ y ^ 2)) * ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
            mul_le_mul_of_nonneg_right hle hI_pos.le
        _ = gap / 2 := by field_simp [ne_of_gt hI_pos]
    have hbound := hstep ε hε_pos hε_lt
    dsimp only [gap] at hε_small hgap_pos
    linarith

/-- **Unconditional Lemma 2.7(i), Case 1 (`0 < L ≤ α² / 2`, `α ≥ 4`):**
For every `C¹` function `φ` on `[0, L]` with `φ 0 = 0`, the Robin-slice Airy energy obeys
`z₁ * ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α * φ(L)²` with **zero loss**. -/
theorem airy_robin_case1_unconditional {α L : ℝ} (hα : 4 ≤ α) (hL0 : 0 < L) (hL : L ≤ α ^ 2 / 2)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x)
    (hφ0 : φ 0 = 0)
    (hcont_φ' : ContinuousOn φ' (Set.Icc (0 : ℝ) L)) :
    airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2 := by
  have hα_pos : 0 < α := by linarith
  have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) L) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hint_φ2 : IntervalIntegrable (fun y => φ y ^ 2) MeasureTheory.volume 0 L :=
    (hcont_φ.pow 2).intervalIntegrable_of_Icc hL0.le
  have hint_E : IntervalIntegrable (fun y => φ' y ^ 2 + y * φ y ^ 2) MeasureTheory.volume 0 L :=
    ((hcont_φ'.pow 2).add (continuousOn_id.mul (hcont_φ.pow 2))).intervalIntegrable_of_Icc hL0.le
  -- For any `0 < ε < z₁`, telescope Picone on `[0, L]`, `[L, R]`, and linear ramp `[R, R + 1]`,
  -- then send `R → ∞`!
  have hstep : ∀ ε : ℝ, 0 < ε → ε < airyFirstZero →
      (airyFirstZero - ε) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) +
        (α / 2 + (L - (airyFirstZero - ε)) / (2 * α) + 1 / (4 * α ^ 2)) * φ L ^ 2 := by
    intro ε hε_pos hε_lt
    set z1 : ℝ := airyFirstZero - ε
    let u : ℝ → ℝ := fun y => airyAi (y - z1)
    let u' : ℝ → ℝ := fun y => airyAi' (y - z1)
    let V : ℝ → ℝ := fun y => y - z1
    let b : ℝ := φ L
    let Φ : ℝ → ℝ := fun y => b * Real.exp (-(α * (y - L)))
    let Φ' : ℝ → ℝ := fun y => -(α * b) * Real.exp (-(α * (y - L)))
    have hu_pos : ∀ y : ℝ, 0 ≤ y → 0 < u y := fun y hy =>
      airyAi_pos_of_gt_neg_airyFirstZero (by dsimp only [z1]; linarith)
    have hu_d : ∀ y : ℝ, HasDerivAt u (u' y) y := fun y => by
      have hlin : HasDerivAt (fun t : ℝ => t - z1) 1 y := (hasDerivAt_id y).sub_const z1
      simpa [u, u', Function.comp_def, mul_one] using (hasDerivAt_airyAi (y - z1)).comp y hlin
    have hu'_d : ∀ y : ℝ, HasDerivAt u' (V y * u y) y := fun y => by
      have hlin : HasDerivAt (fun t : ℝ => t - z1) 1 y := (hasDerivAt_id y).sub_const z1
      simpa [u, u', V, Function.comp_def, mul_one] using (hasDerivAt_airyAi' (y - z1)).comp y hlin
    have hΦ_d : ∀ y : ℝ, HasDerivAt Φ (Φ' y) y := fun y => by
      have h1 : HasDerivAt (fun t : ℝ => -(α * (t - L))) (-α) y := by
        simpa [mul_one] using (((hasDerivAt_id y).sub_const L).const_mul α).fun_neg
      refine (((Real.hasDerivAt_exp (-(α * (y - L)))).comp y h1).const_mul b).congr_deriv ?_
      dsimp only [Φ']; ring
    have hcV : Continuous V := continuous_id.sub continuous_const
    have hcu' : Continuous u' := continuous_airyAi'.comp (continuous_id.sub continuous_const)
    have hcΦ' : Continuous Φ' :=
      continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
    -- 1. Picone on `[0, L]`
    have hpic1 : (u' L / u L) * b ^ 2 ≤ ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2) := by
      have h := picone_ge_sub hL0.le (fun y hy => hu_pos y hy.1) (fun y _ => hu_d y)
        (fun y _ => hu'_d y) hφ hcV.continuousOn hcont_φ' hcu'.continuousOn
      simpa [b, hφ0] using h
    -- 2. For every `R ≥ L`, telescope `[L, R]` + `[R, R + 1]`
    have hR_bound : ∀ R : ℝ, L ≤ R →
        0 ≤ (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2)) +
            (∫ y in L..R, (Φ' y ^ 2 + V y * Φ y ^ 2)) +
            (R + 2) * b ^ 2 * Real.exp (-(2 * α * (R - L))) := by
      intro R hLR
      have hpic2 : (u' R / u R) * Φ R ^ 2 - (u' L / u L) * b ^ 2 ≤
          ∫ y in L..R, (Φ' y ^ 2 + V y * Φ y ^ 2) := by
        have h := picone_ge_sub hLR (fun y hy => hu_pos y (by linarith [hy.1]))
          (fun y _ => hu_d y) (fun y _ => hu'_d y) (fun y _ => hΦ_d y)
          hcV.continuousOn hcΦ'.continuousOn hcu'.continuousOn
        have hΦL : Φ L = b := by simp [Φ]
        rwa [hΦL] at h
      let ψ : ℝ → ℝ := fun y => Φ R * (R + 1 - y)
      let ψ' : ℝ → ℝ := fun _ => -Φ R
      have hψ_d : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y := fun y => by
        have h1 : HasDerivAt (fun t : ℝ => R + 1 - t) (-1) y := by
          have := (hasDerivAt_id y).neg.const_add (R + 1)
          simpa [sub_eq_add_neg] using this
        refine (h1.const_mul (Φ R)).congr_deriv ?_
        dsimp only [ψ']; ring
      have hpic3 : -(u' R / u R) * Φ R ^ 2 ≤ ∫ y in R..(R + 1), (ψ' y ^ 2 + V y * ψ y ^ 2) := by
        have h := picone_ge_sub (by linarith : R ≤ R + 1)
          (fun y hy => hu_pos y (by linarith [hy.1]))
          (fun y _ => hu_d y) (fun y _ => hu'_d y) (fun y _ => hψ_d y)
          hcV.continuousOn continuousOn_const hcu'.continuousOn
        have hψR : ψ R = Φ R := by simp [ψ]
        have hψR1 : ψ (R + 1) = 0 := by simp [ψ]
        rw [hψR, hψR1] at h
        simpa using h
      have hcap3 : ∫ y in R..(R + 1), (ψ' y ^ 2 + V y * ψ y ^ 2) ≤
          (R + 2) * b ^ 2 * Real.exp (-(2 * α * (R - L))) := by
        have hint_ψ : IntervalIntegrable (fun y => ψ' y ^ 2 + V y * ψ y ^ 2)
            MeasureTheory.volume R (R + 1) := by
          have hc : Continuous (fun y => ψ' y ^ 2 + V y * ψ y ^ 2) := by
            dsimp only [ψ', ψ, V]
            fun_prop
          exact hc.intervalIntegrable _ _
        have hle_pt : ∀ y ∈ Set.Icc R (R + 1),
            ψ' y ^ 2 + V y * ψ y ^ 2 ≤ (R + 2) * Φ R ^ 2 := by
          intro y hy
          dsimp only [ψ, ψ', V]
          have h1 : (R + 1 - y) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          have hV_le : y - z1 ≤ R + 1 := by dsimp only [z1]; linarith [hy.2]
          have hVψ : (y - z1) * (Φ R * (R + 1 - y)) ^ 2 ≤ (R + 1) * Φ R ^ 2 := by
            by_cases hVnn : 0 ≤ y - z1
            · calc (y - z1) * (Φ R * (R + 1 - y)) ^ 2
                  = (y - z1) * Φ R ^ 2 * (R + 1 - y) ^ 2 := by ring
                _ ≤ (y - z1) * Φ R ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (y - z1) * Φ R ^ 2 := mul_one _
                _ ≤ (R + 1) * Φ R ^ 2 := mul_le_mul_of_nonneg_right hV_le (sq_nonneg _)
            · push Not at hVnn
              have hneg : (y - z1) * (Φ R * (R + 1 - y)) ^ 2 ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hVnn.le (sq_nonneg _)
              have hpos : 0 ≤ (R + 1) * Φ R ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
              linarith
          have hsq_neg : (-Φ R) ^ 2 = Φ R ^ 2 := by ring
          linarith
        have hmono := intervalIntegral.integral_mono_on (by linarith : R ≤ R + 1) hint_ψ
          intervalIntegrable_const hle_pt
        have hconst : ∫ _ in R..(R + 1), (R + 2) * Φ R ^ 2 = (R + 2) * Φ R ^ 2 := by
          simp [intervalIntegral.integral_const]
        have hΦsq : Φ R ^ 2 = b ^ 2 * Real.exp (-(2 * α * (R - L))) := by
          dsimp only [Φ]
          rw [mul_pow, sq (Real.exp (-(α * (R - L)))), ← Real.exp_add]
          congr 2; ring
        rw [hconst, hΦsq] at hmono
        linarith
      linarith
    -- 3. Send `R → ∞`
    have hΦ_int : MeasureTheory.IntegrableOn (fun y => Φ' y ^ 2 + V y * Φ y ^ 2)
        (Set.Ioi L) MeasureTheory.volume := by
      have hderiv_eq : ∀ y : ℝ, Φ' y ^ 2 + V y * Φ y ^ 2 =
          (deriv Φ y) ^ 2 + (y - z1) * (Φ y) ^ 2 := fun y => by
        rw [(hΦ_d y).deriv]
      -- Direct domination by `C * exp (-α (y - L))`
      have hexp_int : ∀ c : ℝ, 0 < c →
          MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-(c * (y - L))))
            (Set.Ioi L) MeasureTheory.volume := by
        intro c hc
        have h1 := integrableOn_exp_mul_Ioi (by linarith : -c < 0) L
        have h2 : (fun y : ℝ => Real.exp (-(c * (y - L)))) =
            fun y : ℝ => Real.exp (c * L) * Real.exp (-c * y) := by
          funext y; rw [← Real.exp_add]; congr 1; ring
        rw [h2]; exact h1.const_mul _
      let C0 : ℝ := b ^ 2 * (α ^ 2 + |L - z1| + 1 / α)
      have hdom : MeasureTheory.IntegrableOn (fun y : ℝ => C0 * Real.exp (-(α * (y - L))))
          (Set.Ioi L) MeasureTheory.volume := (hexp_int α hα_pos).const_mul C0
      have hc : Continuous (fun y => Φ' y ^ 2 + V y * Φ y ^ 2) :=
        (hcΦ'.pow 2).add (hcV.mul ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).neg))).pow 2))
      refine hdom.mono' hc.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hyL : 0 < y - L := sub_pos.mpr hy
      have hsplit : Real.exp (-(α * (y - L))) ^ 2 =
          Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L))) := sq _
      have hexp_le1 : Real.exp (-(α * (y - L))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hylin : (y - L) * Real.exp (-(α * (y - L))) ≤ 1 / α := by
        have h1 : α * (y - L) ≤ Real.exp (α * (y - L)) := by
          linarith [Real.add_one_le_exp (α * (y - L))]
        have h2 : α * (y - L) * Real.exp (-(α * (y - L))) ≤ 1 := by
          calc α * (y - L) * Real.exp (-(α * (y - L)))
              ≤ Real.exp (α * (y - L)) * Real.exp (-(α * (y - L))) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [le_div_iff₀ hα_pos]; linarith
      have hrew_pt : Φ' y ^ 2 + V y * Φ y ^ 2 =
          b ^ 2 * (α ^ 2 + (L - z1) + (y - L)) *
            (Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L)))) := by
        dsimp only [Φ, Φ', V]; ring
      rw [Real.norm_eq_abs, hrew_pt, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b),
        abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have habs_le : |α ^ 2 + (L - z1) + (y - L)| ≤ α ^ 2 + |L - z1| + (y - L) := by
        calc |α ^ 2 + (L - z1) + (y - L)|
            ≤ |α ^ 2 + (L - z1)| + |y - L| := abs_add_le _ _
          _ ≤ (|α ^ 2| + |L - z1|) + (y - L) := by
              rw [abs_of_pos hyL]; linarith [abs_add_le (α ^ 2) (L - z1)]
          _ = α ^ 2 + |L - z1| + (y - L) := by rw [abs_of_nonneg (sq_nonneg α)]
      have hprod_le : (α ^ 2 + |L - z1| + (y - L)) * Real.exp (-(α * (y - L))) ≤
          α ^ 2 + |L - z1| + 1 / α := by
        have h1 : (α ^ 2 + |L - z1|) * Real.exp (-(α * (y - L))) ≤ α ^ 2 + |L - z1| := by
          have hnn : 0 ≤ α ^ 2 + |L - z1| := by positivity
          nlinarith
        linarith
      dsimp only [C0]
      calc b ^ 2 * |α ^ 2 + (L - z1) + (y - L)| * (Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L))))
          ≤ b ^ 2 * (α ^ 2 + |L - z1| + (y - L)) * (Real.exp (-(α * (y - L))) * Real.exp (-(α * (y - L)))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_le (sq_nonneg b)) (by positivity)
        _ = b ^ 2 * ((α ^ 2 + |L - z1| + (y - L)) * Real.exp (-(α * (y - L)))) * Real.exp (-(α * (y - L))) := by ring
        _ ≤ b ^ 2 * (α ^ 2 + |L - z1| + 1 / α) * Real.exp (-(α * (y - L))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg b)) (Real.exp_pos _).le
    have hlim_tail : Filter.Tendsto (fun R : ℝ => ∫ y in L..R, (Φ' y ^ 2 + V y * Φ y ^ 2))
        Filter.atTop (nhds (∫ y in Set.Ioi L, (Φ' y ^ 2 + V y * Φ y ^ 2))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi L hΦ_int Filter.tendsto_id
    have hlim_ramp : Filter.Tendsto (fun R : ℝ => (R + 2) * b ^ 2 * Real.exp (-(2 * α * (R - L))))
        Filter.atTop (nhds 0) := by
      have h2α : 0 < 2 * α := by positivity
      have hlin : Filter.Tendsto (fun R : ℝ => 2 * α * (R - L)) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop h2α
      have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      have h1 : Filter.Tendsto (fun R : ℝ => (2 * α * (R - L)) * Real.exp (-(2 * α * (R - L))))
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
      have hrew : (fun R : ℝ => (R + 2) * b ^ 2 * Real.exp (-(2 * α * (R - L)))) =
          fun R : ℝ => (b ^ 2 / (2 * α)) * ((2 * α * (R - L)) * Real.exp (-(2 * α * (R - L)))) +
            ((L + 2) * b ^ 2) * Real.exp (-(2 * α * (R - L))) := by
        funext R; field_simp [h2α.ne']; ring
      rw [hrew]
      simpa [mul_zero, add_zero] using (h1.const_mul (b ^ 2 / (2 * α))).add (h0.const_mul ((L + 2) * b ^ 2))
    have hlim_tot := ((tendsto_const_nhds (x := ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2))).add hlim_tail).add hlim_ramp
    have hnonneg : 0 ≤ (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + V y * φ y ^ 2)) +
        (∫ y in Set.Ioi L, (Φ' y ^ 2 + V y * Φ y ^ 2)) + 0 :=
      ge_of_tendsto hlim_tot (Filter.eventually_atTop.mpr ⟨L, hR_bound⟩)
    have htail_eq : ∫ y in Set.Ioi L, (Φ' y ^ 2 + V y * Φ y ^ 2) =
        (α / 2 + (L - z1) / (2 * α) + 1 / (4 * α ^ 2)) * b ^ 2 := by
      have hcongr : (fun y => Φ' y ^ 2 + V y * Φ y ^ 2) =
          fun y => (deriv Φ y) ^ 2 + (y - z1) * (Φ y) ^ 2 := funext fun y => by rw [(hΦ_d y).deriv]
      rw [hcongr]
      exact airy_case1_tail_integral_eq (L := L) (z1 := z1) (b := b) hα_pos
    have hrew_int : (fun y => φ' y ^ 2 + V y * φ y ^ 2) =
        fun y => (φ' y ^ 2 + y * φ y ^ 2) - z1 * φ y ^ 2 := by
      funext y; dsimp only [V]; ring
    rw [htail_eq, hrew_int, intervalIntegral.integral_sub hint_E (hint_φ2.const_mul z1),
      intervalIntegral.integral_const_mul] at hnonneg
    dsimp only [z1, b] at hnonneg
    linarith
  -- 4. Send `ε → 0⁺` to get exact `z₁` coefficient, then apply `airy_robin_case1_coeff_lt`
  have hlim_eps : airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) +
      (α / 2 + (L - airyFirstZero) / (2 * α) + 1 / (4 * α ^ 2)) * φ L ^ 2 := by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := airyFirstZero * (∫ y in (0 : ℝ)..L, φ y ^ 2) -
      ((∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) +
        (α / 2 + (L - airyFirstZero) / (2 * α) + 1 / (4 * α ^ 2)) * φ L ^ 2)
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    set K : ℝ := (∫ y in (0 : ℝ)..L, φ y ^ 2) + φ L ^ 2 / (2 * α) + 1
    have hφ2_nn : 0 ≤ ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
      intervalIntegral.integral_nonneg hL0.le fun y _ => sq_nonneg _
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    let ε : ℝ := min (airyFirstZero / 2) (gap / (2 * K))
    have hε_pos : 0 < ε := lt_min (half_pos airyFirstZero_pos) (by positivity)
    have hε_lt : ε < airyFirstZero := lt_of_le_of_lt (min_le_left _ _) (half_lt_self airyFirstZero_pos)
    have hbd := hstep ε hε_pos hε_lt
    have hε_le : ε * K ≤ gap / 2 := by
      calc ε * K ≤ (gap / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
        _ = gap / 2 := by field_simp [hK_pos.ne']
    have hcoeff_split : (α / 2 + (L - (airyFirstZero - ε)) / (2 * α) + 1 / (4 * α ^ 2)) * φ L ^ 2 =
        (α / 2 + (L - airyFirstZero) / (2 * α) + 1 / (4 * α ^ 2)) * φ L ^ 2 + ε * (φ L ^ 2 / (2 * α)) := by
      field_simp [hα_pos.ne']; ring
    rw [hcoeff_split] at hbd
    dsimp only [gap, K] at hε_le hgap_pos
    nlinarith
  have hcoeff_lt := airy_robin_case1_coeff_lt hα hL airyFirstZero_pos
  nlinarith [sq_nonneg (φ L)]

/-! ### Explicit `C¹` Cubic-Hermite IMS Cutoff for Case 2 (`L > α² / 2`) -/

/-- `C¹` cubic-Hermite ramp transitioning from `0` on `(-∞, a]` to `1` on `[b, ∞)` with
vanishing derivative at both endpoints `a` and `b`. -/
noncomputable def hermiteRamp (a b y : ℝ) : ℝ :=
  if y ≤ a then 0
  else if b ≤ y then 1
  else 3 * ((y - a) / (b - a)) ^ 2 - 2 * ((y - a) / (b - a)) ^ 3

/-- Continuous derivative of `hermiteRamp a b`. -/
noncomputable def hermiteRamp' (a b y : ℝ) : ℝ :=
  if y ≤ a then 0
  else if b ≤ y then 0
  else 6 * ((y - a) / (b - a)) * (1 - (y - a) / (b - a)) / (b - a)

theorem hermiteRamp_eq_zero_of_le {a b y : ℝ} (hy : y ≤ a) : hermiteRamp a b y = 0 := by
  unfold hermiteRamp; rw [if_pos hy]

theorem hermiteRamp_eq_one_of_ge {a b y : ℝ} (hab : a < b) (hy : b ≤ y) : hermiteRamp a b y = 1 := by
  unfold hermiteRamp; rw [if_neg (by linarith), if_pos hy]

theorem hermiteRamp'_bounds {a b y : ℝ} (hab : a < b) :
    0 ≤ hermiteRamp' a b y ∧ hermiteRamp' a b y ≤ 3 / (2 * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold hermiteRamp'
  split_ifs with h1 h2
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, by positivity⟩
  · push Not at h1 h2
    set t : ℝ := (y - a) / (b - a)
    have ht0 : 0 < t := div_pos (sub_pos.mpr h1) hba
    have ht1 : t < 1 := (div_lt_one hba).mpr (by linarith)
    constructor
    · positivity
    · have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      calc 6 * t * (1 - t) / (b - a)
          = 6 * (t * (1 - t)) / (b - a) := by ring
        _ ≤ 6 * (1 / 4) / (b - a) := div_le_div_of_nonneg_right (by linarith) hba.le
        _ = 3 / (2 * (b - a)) := by field_simp [hba.ne']; ring

theorem hasDerivAt_hermiteRamp {a b : ℝ} (hab : a < b) (y : ℝ) :
    HasDerivAt (hermiteRamp a b) (hermiteRamp' a b y) y := by
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hya : y < a
  · have hev : hermiteRamp a b =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hya] with t ht
      exact hermiteRamp_eq_zero_of_le (le_of_lt ht)
    have h' : hermiteRamp' a b y = 0 := by unfold hermiteRamp'; rw [if_pos hya.le]
    rw [h']
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hya
    rcases eq_or_lt_of_le hya with rfl | hya_gt
    · -- Transition at `y = a`: derivative is `0`
      have h' : hermiteRamp' a b a = 0 := by unfold hermiteRamp'; rw [if_pos le_rfl]
      rw [h', hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Filter.Tendsto (fun t : ℝ => (3 / (b - a) ^ 2) * |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => (3 / (b - a) ^ 2) * |t|) :=
          continuous_const.mul continuous_abs
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h0
      have hmem : Metric.ball (0 : ℝ) (b - a) ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hba)
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht htnz
      have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp htnz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [hermiteRamp_eq_zero_of_le le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases ht0 : t ≤ 0
      · rw [hermiteRamp_eq_zero_of_le (by linarith), mul_zero, abs_zero]; positivity
      · push Not at ht0
        have hltb : a + t < b := by linarith [(abs_lt.mp ht).2]
        have hval : hermiteRamp a b (a + t) = 3 * (t / (b - a)) ^ 2 - 2 * (t / (b - a)) ^ 3 := by
          unfold hermiteRamp
          rw [if_neg (by linarith), if_neg (by linarith)]
          simp
        rw [hval]
        have hrew : t⁻¹ * (3 * (t / (b - a)) ^ 2 - 2 * (t / (b - a)) ^ 3) =
            (t / (b - a) ^ 2) * (3 - 2 * (t / (b - a))) := by
          field_simp [htne, hba.ne']
        rw [hrew, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hba)]
        have htb1 : t / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
        have htb0 : 0 < t / (b - a) := div_pos ht0 hba
        have hf : |3 - 2 * (t / (b - a))| ≤ 3 := by rw [abs_le]; constructor <;> linarith
        calc |t| / (b - a) ^ 2 * |3 - 2 * (t / (b - a))|
            ≤ |t| / (b - a) ^ 2 * 3 := mul_le_mul_of_nonneg_left hf (by positivity)
          _ = 3 / (b - a) ^ 2 * |t| := by ring
    · by_cases hyb : y < b
      · -- Interior `(a, b)`
        have hev : hermiteRamp a b =ᶠ[nhds y]
            fun t => 3 * ((t - a) / (b - a)) ^ 2 - 2 * ((t - a) / (b - a)) ^ 3 := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hya_gt, hyb⟩] with t ht
          unfold hermiteRamp
          rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr ht.2)]
        have h' : hermiteRamp' a b y =
            6 * ((y - a) / (b - a)) * (1 - (y - a) / (b - a)) / (b - a) := by
          unfold hermiteRamp'
          rw [if_neg (not_le.mpr hya_gt), if_neg (not_le.mpr hyb)]
        rw [h']
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have hu : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) y :=
          ((hasDerivAt_id y).sub_const a).div_const (b - a)
        have h2 := (hu.pow 2).const_mul (3 : ℝ)
        have h3 := (hu.pow 3).const_mul (2 : ℝ)
        refine (h2.sub h3).congr_deriv ?_
        ring
      · push Not at hyb
        rcases eq_or_lt_of_le hyb with rfl | hyb_gt
        · -- Transition at `y = b`: derivative is `0`
          have h' : hermiteRamp' a b b = 0 := by
            unfold hermiteRamp'; rw [if_neg (not_le.mpr hab), if_pos le_rfl]
          rw [h', hasDerivAt_iff_tendsto_slope_zero]
          have h0 : Filter.Tendsto (fun t : ℝ => (3 / (b - a) ^ 2) * |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
            have hc : Continuous (fun t : ℝ => (3 / (b - a) ^ 2) * |t|) :=
              continuous_const.mul continuous_abs
            simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ h0
          have hmem : Metric.ball (0 : ℝ) (b - a) ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hba)
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht htnz
          have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp htnz
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          rw [hermiteRamp_eq_one_of_ge hab le_rfl, smul_eq_mul, Real.norm_eq_abs]
          by_cases ht0 : 0 ≤ t
          · rw [hermiteRamp_eq_one_of_ge hab (by linarith), sub_self, mul_zero, abs_zero]; positivity
          · push Not at ht0
            have hgta : a < b + t := by linarith [(abs_lt.mp ht).1]
            have hval : hermiteRamp a b (b + t) =
                3 * ((b + t - a) / (b - a)) ^ 2 - 2 * ((b + t - a) / (b - a)) ^ 3 := by
              unfold hermiteRamp
              rw [if_neg (not_le.mpr hgta), if_neg (by linarith)]
            rw [hval]
            set s : ℝ := -t
            have hs0 : 0 < s := by linarith
            have hs_lt : s < b - a := by linarith
            have hsub : (b + t - a) / (b - a) = 1 - s / (b - a) := by
              dsimp only [s]; field_simp [hba.ne']; ring
            rw [hsub]
            have hpoly : 3 * (1 - s / (b - a)) ^ 2 - 2 * (1 - s / (b - a)) ^ 3 - 1 =
                -(s / (b - a)) ^ 2 * (3 - 2 * (s / (b - a))) := by ring
            rw [hpoly]
            have hrew : t⁻¹ * (-(s / (b - a)) ^ 2 * (3 - 2 * (s / (b - a)))) =
                (s / (b - a) ^ 2) * (3 - 2 * (s / (b - a))) := by
              dsimp only [s]; field_simp [htne, hba.ne']
            rw [hrew, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hba)]
            have hsb1 : s / (b - a) < 1 := (div_lt_one hba).mpr hs_lt
            have hsb0 : 0 < s / (b - a) := div_pos hs0 hba
            have hf : |3 - 2 * (s / (b - a))| ≤ 3 := by rw [abs_le]; constructor <;> linarith
            have habs_s : |s| = |t| := by dsimp only [s]; exact abs_neg t
            rw [habs_s]
            calc |t| / (b - a) ^ 2 * |3 - 2 * (s / (b - a))|
                ≤ |t| / (b - a) ^ 2 * 3 := mul_le_mul_of_nonneg_left hf (by positivity)
              _ = 3 / (b - a) ^ 2 * |t| := by ring
        · -- `b < y`
          have hev : hermiteRamp a b =ᶠ[nhds y] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hyb_gt] with t ht
            exact hermiteRamp_eq_one_of_ge hab (le_of_lt ht)
          have h' : hermiteRamp' a b y = 0 := by
            unfold hermiteRamp'; rw [if_neg (by linarith), if_pos hyb_gt.le]
          rw [h']
          exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev

theorem continuous_hermiteRamp' {a b : ℝ} (hab : a < b) : Continuous (hermiteRamp' a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let p : ℝ → ℝ := fun y => 6 * ((y - a) / (b - a)) * (1 - (y - a) / (b - a)) / (b - a)
  have hp_cont : Continuous p := by
    have hu : Continuous (fun y : ℝ => (y - a) / (b - a)) :=
      (continuous_id.sub continuous_const).div_const _
    exact (((continuous_const.mul hu).mul (continuous_const.sub hu)).div_const _)
  have hpa : p a = 0 := by simp [p]
  have hpb : p b = 0 := by simp [p, div_self hba.ne']
  have hrew : hermiteRamp' a b = fun y => max 0 (p y) := by
    funext y
    unfold hermiteRamp'
    split_ifs with h1 h2
    · symm; rw [max_eq_left_iff]; dsimp only [p]
      have hle0 : (y - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
      have hge1 : 1 ≤ 1 - (y - a) / (b - a) := by linarith
      have hnp : 6 * ((y - a) / (b - a)) * (1 - (y - a) / (b - a)) ≤ 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnp hba.le
    · push Not at h1
      symm; rw [max_eq_left_iff]; dsimp only [p]
      have hge1 : 1 ≤ (y - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      have hnp : 6 * ((y - a) / (b - a)) * (1 - (y - a) / (b - a)) ≤ 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnp hba.le
    · push Not at h1 h2
      symm; rw [max_eq_right_iff]; dsimp only [p]
      have h0 : 0 < (y - a) / (b - a) := div_pos (sub_pos.mpr h1) hba
      have h1' : (y - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
      positivity
  rw [hrew]
  exact continuous_const.max hp_cont

/-- **Unconditional Lemma 2.7(i), Case 2 (`L > α² / 2`, `α ≥ 4`):**
Constructs the explicit `C¹` IMS partition `η₁ = cos ∘ θ`, `η₂ = sin ∘ θ` via `hermiteRamp`,
closing Case 2 unconditionally with explicit constant `C = (3 π)²`. -/
theorem airy_robin_case2_unconditional {α L : ℝ} (hα : 4 ≤ α) (hL : α ^ 2 / 2 < L)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x)
    (hφ0 : φ 0 = 0)
    (hcont_φ' : ContinuousOn φ' (Set.Icc (0 : ℝ) L)) :
    (airyFirstZero - (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2 := by
  have hα_pos : 0 < α := by linarith
  set a : ℝ := α ^ 2 / 4
  set b : ℝ := α ^ 2 / 2
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; nlinarith
  have hL0 : 0 < L := lt_trans (lt_trans ha_pos hab) hL
  let θ : ℝ → ℝ := fun y => (Real.pi / 2) * hermiteRamp a b y
  let θ' : ℝ → ℝ := fun y => (Real.pi / 2) * hermiteRamp' a b y
  let η₁ : ℝ → ℝ := fun y => Real.cos (θ y)
  let η₁' : ℝ → ℝ := fun y => -Real.sin (θ y) * θ' y
  let η₂ : ℝ → ℝ := fun y => Real.sin (θ y)
  let η₂' : ℝ → ℝ := fun y => Real.cos (θ y) * θ' y
  have hθ_d : ∀ y : ℝ, HasDerivAt θ (θ' y) y := fun y =>
    (hasDerivAt_hermiteRamp hab y).const_mul (Real.pi / 2)
  have hη₁_d : ∀ y : ℝ, HasDerivAt η₁ (η₁' y) y := fun y => by
    simpa [η₁, η₁', Function.comp_def] using (Real.hasDerivAt_cos (θ y)).comp y (hθ_d y)
  have hη₂_d : ∀ y : ℝ, HasDerivAt η₂ (η₂' y) y := fun y => by
    simpa [η₂, η₂', Function.comp_def] using (Real.hasDerivAt_sin (θ y)).comp y (hθ_d y)
  have hcθ : Continuous θ := continuous_iff_continuousAt.mpr fun y => (hθ_d y).continuousAt
  have hcθ' : Continuous θ' := continuous_const.mul (continuous_hermiteRamp' hab)
  have hcη₁ : Continuous η₁ := Real.continuous_cos.comp hcθ
  have hcη₂ : Continuous η₂ := Real.continuous_sin.comp hcθ
  have hcη₁' : Continuous η₁' := (Real.continuous_sin.comp hcθ).neg.mul hcθ'
  have hcη₂' : Continuous η₂' := (Real.continuous_cos.comp hcθ).mul hcθ'
  have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) L) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hsum : ∀ y ∈ Set.Icc (0 : ℝ) L, η₁ y ^ 2 + η₂ y ^ 2 = 1 := fun y _ => by
    dsimp only [η₁, η₂]; rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ y)
  have hIMS := ims_1d_integral_identity hL0.le hsum (fun y _ => hη₁_d y) (fun y _ => hη₂_d y) hφ
    hcη₁'.continuousOn hcη₂'.continuousOn hcont_φ'
  -- Bound the IMS error term `(η₁')² + (η₂')² = (θ')² ≤ (3 π)² α^{-4}`
  have hθ'_le : ∀ y : ℝ, η₁' y ^ 2 + η₂' y ^ 2 ≤ (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ)) := fun y => by
    have hsq : η₁' y ^ 2 + η₂' y ^ 2 = θ' y ^ 2 := by
      dsimp only [η₁', η₂']
      have := Real.sin_sq_add_cos_sq (θ y)
      nlinarith
    rw [hsq]
    have hbd := hermiteRamp'_bounds (y := y) hab
    have hba_eq : b - a = α ^ 2 / 4 := by dsimp only [a, b]; ring
    have hθ_nn : 0 ≤ θ' y := mul_nonneg (by positivity) hbd.1
    have hθ_ub : θ' y ≤ 3 * Real.pi / α ^ 2 := by
      dsimp only [θ']
      have h1 := mul_le_mul_of_nonneg_left hbd.2 (by positivity : 0 ≤ Real.pi / 2)
      rw [hba_eq] at h1
      have hsimp : Real.pi / 2 * (3 / (2 * (α ^ 2 / 4))) = 3 * Real.pi / α ^ 2 := by
        field_simp [hα_pos.ne']; ring
      linarith
    have hpow4 : (3 * Real.pi / α ^ 2) ^ 2 = (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, show (α ^ 2) ^ 2 = α ^ (4 : ℕ) by ring,
        ← Real.rpow_natCast α 4, ← Real.rpow_neg hα_pos.le]
      norm_num
    rw [← hpow4]
    exact pow_le_pow_left₀ hθ_nn hθ_ub 2
  -- Split potential term `y φ² = y (η₁ φ)² + y (η₂ φ)²`
  have hi_pot1 : IntervalIntegrable (fun y => y * (η₁ y * φ y) ^ 2) MeasureTheory.volume 0 L :=
    (continuousOn_id.mul ((hcη₁.continuousOn.mul hcont_φ).pow 2)).intervalIntegrable_of_Icc hL0.le
  have hi_pot2 : IntervalIntegrable (fun y => y * (η₂ y * φ y) ^ 2) MeasureTheory.volume 0 L :=
    (continuousOn_id.mul ((hcη₂.continuousOn.mul hcont_φ).pow 2)).intervalIntegrable_of_Icc hL0.le
  have hpot_split : ∫ y in (0 : ℝ)..L, y * φ y ^ 2 =
      (∫ y in (0 : ℝ)..L, y * (η₁ y * φ y) ^ 2) + (∫ y in (0 : ℝ)..L, y * (η₂ y * φ y) ^ 2) := by
    rw [← intervalIntegral.integral_add hi_pot1 hi_pot2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL0.le] at hy
    have hs := hsum y hy
    linear_combination -(y * φ y ^ 2) * hs
  -- Split norm term `φ² = (η₁ φ)² + (η₂ φ)²`
  have hi_n1 : IntervalIntegrable (fun y => (η₁ y * φ y) ^ 2) MeasureTheory.volume 0 L :=
    ((hcη₁.continuousOn.mul hcont_φ).pow 2).intervalIntegrable_of_Icc hL0.le
  have hi_n2 : IntervalIntegrable (fun y => (η₂ y * φ y) ^ 2) MeasureTheory.volume 0 L :=
    ((hcη₂.continuousOn.mul hcont_φ).pow 2).intervalIntegrable_of_Icc hL0.le
  have hnorm_split : ∫ y in (0 : ℝ)..L, φ y ^ 2 =
      (∫ y in (0 : ℝ)..L, (η₁ y * φ y) ^ 2) + (∫ y in (0 : ℝ)..L, (η₂ y * φ y) ^ 2) := by
    rw [← intervalIntegral.integral_add hi_n1 hi_n2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL0.le] at hy
    have hs := hsum y hy
    nlinarith [sq_nonneg (φ y)]
  -- Lower bound `E₁` via `airy_dirichlet_picone_all` on `[0, b]` (since `η₁ = 0` on `[b, L]`)
  have hη₁_zero_ge_b : ∀ y : ℝ, b ≤ y → η₁ y = 0 := fun y hy => by
    dsimp only [η₁, θ]; rw [hermiteRamp_eq_one_of_ge hab hy, mul_one, Real.cos_pi_div_two]
  have hη₁'_zero_ge_b : ∀ y : ℝ, b ≤ y → η₁' y = 0 := fun y hy => by
    dsimp only [η₁', θ', hermiteRamp']
    rw [if_neg (by linarith), if_pos hy, mul_zero, mul_zero]
  have hE1_ge : airyFirstZero * ∫ y in (0 : ℝ)..L, (η₁ y * φ y) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (η₁' y * φ y + η₁ y * φ' y) ^ 2) +
      (∫ y in (0 : ℝ)..L, y * (η₁ y * φ y) ^ 2) := by
    have hb0 : 0 < b := lt_trans ha_pos hab
    have hψ1_d : ∀ y ∈ Set.Icc (0 : ℝ) b,
        HasDerivAt (fun t => η₁ t * φ t) (η₁' y * φ y + η₁ y * φ' y) y := fun y hy =>
      (hη₁_d y).mul (hφ y ⟨hy.1, hy.2.trans hL.le⟩)
    have hpic1 := airy_dirichlet_picone_all hb0 hψ1_d (by simp [hφ0])
      (by simp [hη₁_zero_ge_b b le_rfl])
      ((hcη₁'.continuousOn.mul (hcont_φ.mono (Set.Icc_subset_Icc le_rfl hL.le))).add
        (hcη₁.continuousOn.mul (hcont_φ'.mono (Set.Icc_subset_Icc le_rfl hL.le))))
    have hi_k1 : IntervalIntegrable (fun y => (η₁' y * φ y + η₁ y * φ' y) ^ 2) MeasureTheory.volume 0 L :=
      (((hcη₁'.continuousOn.mul hcont_φ).add (hcη₁.continuousOn.mul hcont_φ')).pow 2).intervalIntegrable_of_Icc hL0.le
    have hb_mem : b ∈ Set.uIcc (0 : ℝ) L := by
      rw [Set.uIcc_of_le hL0.le]; exact ⟨hb0.le, hL.le⟩
    have hE1_split : ∫ y in (0 : ℝ)..L, ((η₁' y * φ y + η₁ y * φ' y) ^ 2 + y * (η₁ y * φ y) ^ 2) =
        (∫ y in (0 : ℝ)..b, ((η₁' y * φ y + η₁ y * φ' y) ^ 2 + y * (η₁ y * φ y) ^ 2)) +
        (∫ y in b..L, ((η₁' y * φ y + η₁ y * φ' y) ^ 2 + y * (η₁ y * φ y) ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hi_k1.add hi_pot1).mono_set (Set.uIcc_subset_uIcc_left hb_mem))
        ((hi_k1.add hi_pot1).mono_set (Set.uIcc_subset_uIcc_right hb_mem))).symm
    have hE1_tail : ∫ y in b..L, ((η₁' y * φ y + η₁ y * φ' y) ^ 2 + y * (η₁ y * φ y) ^ 2) = 0 := by
      have h0 : ∀ y ∈ Set.uIcc b L, (η₁' y * φ y + η₁ y * φ' y) ^ 2 + y * (η₁ y * φ y) ^ 2 = 0 := by
        intro y hy; rw [Set.uIcc_of_le hL.le] at hy
        rw [hη₁_zero_ge_b y hy.1, hη₁'_zero_ge_b y hy.1]; ring
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hN1_split : ∫ y in (0 : ℝ)..L, (η₁ y * φ y) ^ 2 =
        (∫ y in (0 : ℝ)..b, (η₁ y * φ y) ^ 2) + (∫ y in b..L, (η₁ y * φ y) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi_n1.mono_set (Set.uIcc_subset_uIcc_left hb_mem))
        (hi_n1.mono_set (Set.uIcc_subset_uIcc_right hb_mem))).symm
    have hN1_tail : ∫ y in b..L, (η₁ y * φ y) ^ 2 = 0 := by
      have h0 : ∀ y ∈ Set.uIcc b L, (η₁ y * φ y) ^ 2 = 0 := by
        intro y hy; rw [Set.uIcc_of_le hL.le] at hy
        rw [hη₁_zero_ge_b y hy.1]; ring
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add hi_k1 hi_pot1, hE1_split, hE1_tail, add_zero,
      hN1_split, hN1_tail, add_zero]
    exact hpic1
  -- Lower bound `E₂` via potential floor `y ≥ a = α² / 4 ≥ 4 > z₁` on `supp η₂`
  have hη₂_zero_le_a : ∀ y : ℝ, y ≤ a → η₂ y = 0 := fun y hy => by
    dsimp only [η₂, θ]; rw [hermiteRamp_eq_zero_of_le hy, mul_zero, Real.sin_zero]
  have hE2_ge : airyFirstZero * ∫ y in (0 : ℝ)..L, (η₂ y * φ y) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (η₂' y * φ y + η₂ y * φ' y) ^ 2) +
      (∫ y in (0 : ℝ)..L, y * (η₂ y * φ y) ^ 2) := by
    have hk2_nn : 0 ≤ ∫ y in (0 : ℝ)..L, (η₂' y * φ y + η₂ y * φ' y) ^ 2 :=
      intervalIntegral.integral_nonneg hL0.le fun y _ => sq_nonneg _
    have hz1_le_a : airyFirstZero ≤ a := by
      have hz4 := airyFirstZero_lt_four
      dsimp only [a]; nlinarith
    have hpt : ∀ y ∈ Set.Icc (0 : ℝ) L, airyFirstZero * (η₂ y * φ y) ^ 2 ≤ y * (η₂ y * φ y) ^ 2 := by
      intro y _
      by_cases hya : y ≤ a
      · rw [hη₂_zero_le_a y hya]; simp
      · push Not at hya
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmono := intervalIntegral.integral_mono_on hL0.le (hi_n2.const_mul airyFirstZero) hi_pot2 hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  -- Upper bound IMS error integral
  have hi_err : IntervalIntegrable (fun y => (η₁' y ^ 2 + η₂' y ^ 2) * φ y ^ 2) MeasureTheory.volume 0 L :=
    (((hcη₁'.continuousOn.pow 2).add (hcη₂'.continuousOn.pow 2)).mul (hcont_φ.pow 2)).intervalIntegrable_of_Icc hL0.le
  have hi_φ2 : IntervalIntegrable (fun y => φ y ^ 2) MeasureTheory.volume 0 L :=
    (hcont_φ.pow 2).intervalIntegrable_of_Icc hL0.le
  have herr_le : ∫ y in (0 : ℝ)..L, (η₁' y ^ 2 + η₂' y ^ 2) * φ y ^ 2 ≤
      ((3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hL0.le hi_err
      (hi_φ2.const_mul ((3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ)))) fun y _ =>
        mul_le_mul_of_nonneg_right (hθ'_le y) (sq_nonneg (φ y))
    rwa [intervalIntegral.integral_const_mul] at hmono
  -- Assemble `∫ ((φ')² + y φ²) + α φ(L)²`
  have hi_k : IntervalIntegrable (fun y => φ' y ^ 2) MeasureTheory.volume 0 L :=
    (hcont_φ'.pow 2).intervalIntegrable_of_Icc hL0.le
  have hi_p : IntervalIntegrable (fun y => y * φ y ^ 2) MeasureTheory.volume 0 L :=
    (continuousOn_id.mul (hcont_φ.pow 2)).intervalIntegrable_of_Icc hL0.le
  rw [intervalIntegral.integral_add hi_k hi_p, hIMS, hpot_split, hnorm_split]
  rw [hnorm_split] at herr_le
  have hbdry_nn : 0 ≤ α * φ L ^ 2 := mul_nonneg hα_pos.le (sq_nonneg _)
  linarith

/-- **Full Unconditional Robin-Slice Airy Variational Lower Bound (Lemma 2.7(i)):**
For every `α ≥ 4`, every `L > 0`, and every `C¹` function `φ` on `[0, L]` with `φ 0 = 0`,
`(z₁ - (3 π)² α^{-4}) * ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α * φ(L)²`. -/
theorem airy_robin_slice_lower_bound {α L : ℝ} (hα : 4 ≤ α) (hL0 : 0 < L)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x)
    (hφ0 : φ 0 = 0)
    (hcont_φ' : ContinuousOn φ' (Set.Icc (0 : ℝ) L)) :
    (airyFirstZero - (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
      (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2 := by
  by_cases hL : L ≤ α ^ 2 / 2
  · have h1 := airy_robin_case1_unconditional hα hL0 hL hφ hφ0 hcont_φ'
    have hnn : 0 ≤ ((3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 := by
      have hα_pos : 0 < α := by linarith
      have hI_nn : 0 ≤ ∫ y in (0 : ℝ)..L, φ y ^ 2 :=
        intervalIntegral.integral_nonneg hL0.le fun y _ => sq_nonneg _
      positivity
    linarith
  · exact airy_robin_case2_unconditional hα (lt_of_not_ge hL) hφ hφ0 hcont_φ'

end IsingAiryLowerBound.Proofs
