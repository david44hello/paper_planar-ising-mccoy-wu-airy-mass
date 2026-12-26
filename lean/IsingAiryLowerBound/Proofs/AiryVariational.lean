-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.AiryProperties
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Robin-Slice Airy Variational Lower Bound (Lemma 2.7(i))

Proves the self-contained analytic core of Paper 261-P Lemma 2.7(i):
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

end IsingAiryLowerBound.Proofs
