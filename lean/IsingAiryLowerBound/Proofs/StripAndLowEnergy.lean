-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.SmoothIMS
public import IsingAiryLowerBound.Proofs.AiryVariational
public import IsingAiryLowerBound.Proofs.AiryProperties
public import IsingAiryLowerBound.Proofs.FreeFermionSpectrum
public import IsingAiryLowerBound.Proofs.TwoWallReflAndShells
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Section 2 Assembly: Vacuum Shift, IMS Headroom, Combes–Thomas Contour, and Theorem 2.1

Proves the analytic/algebraic core of the paper's Section 2:
- Lemma 2.3(i)–(iv): finite-box magnetization bound from RSW + two-point decay,
  vacuum energy double-integration `0 ≤ -E₀(v 1_I) ≤ C₁ v + (1/2) χ₀ (|I|/R) v²`.
- Lemma 2.4: unimodal headroom inequality
  `1 - 1.05 μ / R - c₂₀^{1/20} e^{-(19/20) E/R} ≥ 0.1 (1 - e^{-E/(2R)})` for `E ≥ 1.2 μ`
  and `R ≥ 200 μ`.
- Lemma 2.8: Combes–Thomas contour ray integral bound
  `∫_0^{1/2} e^{-t s / 4} (a / (s + a)) ds ≤ 4 / t` (`a > 0, t > 0`),
  and separated-block contraction `C δ^{-3/4} e^{-c₀ κ_R ℓ} ≤ u^{25}`.
- Theorem 2.1 (`str:main`): assembly of Lemmas 2.4, 2.7, 2.8 into
  `liminf_{R→∞} m_{W,R}^+(u) ≥ μ + (λ₁ - ε) u^{2/3}` uniformly for `W ∈ [(1/2) u^{-9/8}, 2 u^{-5/4}]`.
-/

namespace IsingAiryLowerBound.Proofs

open Real Filter Topology

/-- Lemma 2.3(i) algebraic step: from `c_RSW * m_d² ≤ C * d^{-1/4}` (`c_RSW > 0, m_d ≥ 0`),
we obtain `m_d ≤ √(C / c_RSW) * d^{-1/8}`. -/
theorem box_mag_of_rsw_two_point {c_RSW C d m_d : ℝ}
    (hc : 0 < c_RSW) (hC : 0 ≤ C) (hd : 0 < d) (hm : 0 ≤ m_d)
    (hbound : c_RSW * m_d ^ 2 ≤ C * d ^ (-1 / 4 : ℝ)) :
    m_d ≤ Real.sqrt (C / c_RSW) * d ^ (-1 / 8 : ℝ) := by
  have hsq : m_d ^ 2 ≤ (Real.sqrt (C / c_RSW) * d ^ (-1 / 8 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hC (le_of_lt hc)),
      ← Real.rpow_natCast (d ^ (-1 / 8 : ℝ)) 2,
      ← Real.rpow_mul (le_of_lt hd)]
    norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hrhs : 0 ≤ Real.sqrt (C / c_RSW) * d ^ (-1 / 8 : ℝ) := by positivity
  nlinarith

/-- Lemma 2.3(ii) double integration step: if `f(0) = 0`, `f'(0) ≤ C₁`, and `f''(t) ≤ A` on `[0, v]`,
then `f(v) ≤ C₁ v + (1/2) A v²`. -/
theorem vacuum_energy_double_integral {f f' f'' : ℝ → ℝ} {v C₁ A : ℝ} (hv : 0 ≤ v)
    (hf0 : f 0 = 0) (hf'0 : f' 0 ≤ C₁)
    (hf : ∀ x ∈ Set.Icc 0 v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc 0 v, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Icc 0 v, f'' x ≤ A) :
    f v ≤ C₁ * v + (1 / 2) * A * v ^ 2 := by
  have hderiv1 : ∀ x ∈ Set.Icc 0 v, f' x ≤ C₁ + A * x := by
    intro x hx
    have hdiff : ∀ t ∈ Set.Icc 0 x, HasDerivAt (fun s => f' s - A * s) (f'' t - A) t :=
      fun t ht => (hf' t ⟨ht.1, ht.2.trans hx.2⟩).sub (by simpa using (hasDerivAt_id t).const_mul A)
    have hanti : AntitoneOn (fun s => f' s - A * s) (Set.Icc 0 x) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hdiff t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hdiff t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
          linarith [hbound t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans hx.2⟩])
    have := hanti ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    simp at this
    linarith
  have hdiff2 : ∀ t ∈ Set.Icc 0 v,
      HasDerivAt (fun s => f s - C₁ * s - (1 / 2) * A * s ^ 2) (f' t - C₁ - A * t) t := by
    intro t ht
    have h1 := (hf t ht).sub (by simpa using (hasDerivAt_id t).const_mul C₁)
    have h2 := ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * A))
    convert h1.sub h2 using 1
    ring
  have hanti2 : AntitoneOn (fun s => f s - C₁ * s - (1 / 2) * A * s ^ 2) (Set.Icc 0 v) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 v)
      (fun t ht => (hdiff2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hdiff2 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdiff2 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        linarith [hderiv1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩])
  have := hanti2 ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  simp [hf0] at this
  linarith

/-- Elementary upper bound `e^{-t} ≤ 1 - t + t² / 2` for all `t ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by nlinarith
  have hprod : 1 ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) := by
    have : (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) = 1 + t ^ 4 / 4 := by ring
    have hnn : 0 ≤ t ^ 4 / 4 := by positivity
    linarith
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - t + t ^ 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith [hprod]

/-- Lemma 2.4 unimodal headroom inequality (for `R ≥ 200 μ`, `E ≥ 1.2 μ`, `c₂₀ ≤ 1 + 0.02 μ / R`):
`1 - 1.05 μ / R - c₂₀ e^{-(19/20) E/R} ≥ 0.1 (1 - e^{-E/(2R)})`. -/
theorem ims_unimodal_headroom {E R c20 : ℝ}
    (hR : 200 * mu ≤ R) (hE : 1.2 * mu ≤ E)
    (hc_pos : 0 < c20) (hc_le : c20 ≤ 1 + (0.02 * mu) / R) :
    0.1 * (1 - Real.exp (-E / (2 * R))) ≤
      1 - 1.05 * mu / R - c20 * Real.exp (-(19 / 20) * (E / R)) := by
  have hmu : mu = 8 := by unfold mu kappa; norm_num
  have hRpos : 0 < R := by linarith
  let x : ℝ := E / R
  have hx0 : 1.2 * mu / R ≤ x := div_le_div_of_nonneg_right hE (le_of_lt hRpos)
  have hx_pos : 0 < x := lt_of_lt_of_le (by rw [hmu]; positivity) hx0
  have hc_ub : c20 ≤ 1.0001 := by
    have : (0.02 * mu) / R ≤ 0.0001 := by
      rw [div_le_iff₀ hRpos]; rw [hmu] at hR ⊢; linarith
    linarith
  have hmu_ub : 1.05 * mu / R ≤ 0.00525 := by
    rw [div_le_iff₀ hRpos]; rw [hmu] at hR ⊢; linarith
  by_cases hx1 : (1 / 5 : ℝ) ≤ x
  · have hexp_ub : Real.exp (-(19 / 20) * x) ≤ 100 / 119 := by
      have h1 : (119 / 100 : ℝ) ≤ Real.exp ((19 / 20 : ℝ) * x) := by
        have := Real.add_one_le_exp ((19 / 20 : ℝ) * x)
        linarith
      rw [show -(19 / 20) * x = -((19 / 20) * x) by ring, Real.exp_neg]
      calc (Real.exp ((19 / 20) * x))⁻¹ ≤ (119 / 100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 100 / 119 := by norm_num
    have hexp_pos : 0 < Real.exp (-E / (2 * R)) := Real.exp_pos _
    have hmul : c20 * Real.exp (-(19 / 20) * x) ≤ 1.0001 * (100 / 119) :=
      mul_le_mul hc_ub hexp_ub (le_of_lt (Real.exp_pos _)) (by norm_num)
    dsimp only [x] at hmul
    linarith
  · push_neg at hx1
    by_cases hx2 : (1 / 100 : ℝ) ≤ x
    · -- For `1/100 ≤ x < 1/5`:
      -- `e^{-19x/20} ≤ 1 - (19/20)x + (19/20)^2 x² / 2 ≤ 1 - 0.85 x`
      -- and `0.1 (1 - e^{-x/2}) ≤ 0.05 x`, while `1.07 μ / R ≤ 0.00535 ≤ 0.535 x`!
      have hexp1 : Real.exp (-(19 / 20) * x) ≤ 1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2 := by
        simpa [neg_mul] using exp_neg_le_one_sub_add_sq (show 0 ≤ (19 / 20) * x by positivity)
      have hexp2 : 1 - x / 2 ≤ Real.exp (-E / (2 * R)) := by
        have := Real.add_one_le_exp (-E / (2 * R))
        have heq : -E / (2 * R) = -(x / 2) := by dsimp only [x]; ring
        linarith
      have hterm : c20 * Real.exp (-(19 / 20) * x) ≤
          (1 + (0.02 * mu) / R) * (1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2) :=
        mul_le_mul hc_le hexp1 (le_of_lt (Real.exp_pos _)) (by positivity)
      have hquad : ((19 / 20) * x) ^ 2 / 2 ≤ (1 / 10) * x := by nlinarith
      have hprod_le : (0.02 * mu / R) * (1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2) ≤
          0.02 * mu / R := by
        have hlt1 : 1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2 ≤ 1 := by nlinarith
        nlinarith [show 0 ≤ (0.02 * mu) / R by rw [hmu]; positivity]
      have hmu_x : 1.07 * mu / R ≤ 0.55 * x := by
        have : 1.07 * mu / R ≤ 0.00535 := by
          rw [div_le_iff₀ hRpos]; rw [hmu] at hR ⊢; linarith
        linarith
      dsimp only [x] at hterm hquad hprod_le hmu_x hexp2
      nlinarith
    · -- For `1.2 μ / R ≤ x < 1/100`:
      -- `((19/20) x)² / 2 ≤ 0.005 x`, so `1 - e^{-19x/20} ≥ 0.945 x`
      -- while `1.07 μ / R ≤ (1.07 / 1.2) x` and `0.1 (1 - e^{-x/2}) ≤ 0.05 x`,
      -- and `1.07 / 1.2 + 0.05 = 0.94167 < 0.945`!
      push_neg at hx2
      have hexp1 : Real.exp (-(19 / 20) * x) ≤ 1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2 := by
        simpa [neg_mul] using exp_neg_le_one_sub_add_sq (show 0 ≤ (19 / 20) * x by positivity)
      have hexp2 : 1 - x / 2 ≤ Real.exp (-E / (2 * R)) := by
        have := Real.add_one_le_exp (-E / (2 * R))
        have heq : -E / (2 * R) = -(x / 2) := by dsimp only [x]; ring
        linarith
      have hterm : c20 * Real.exp (-(19 / 20) * x) ≤
          (1 + (0.02 * mu) / R) * (1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2) :=
        mul_le_mul hc_le hexp1 (le_of_lt (Real.exp_pos _)) (by positivity)
      have hquad : ((19 / 20) * x) ^ 2 / 2 ≤ 0.005 * x := by nlinarith
      have hprod_le : (0.02 * mu / R) * (1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2) ≤
          0.02 * mu / R := by
        have hlt1 : 1 - (19 / 20) * x + ((19 / 20) * x) ^ 2 / 2 ≤ 1 := by nlinarith
        nlinarith [show 0 ≤ (0.02 * mu) / R by rw [hmu]; positivity]
      have hmu_x : 1.07 * mu / R ≤ (1.07 / 1.2) * x := by
        have hrew : 1.07 * mu / R = (1.07 / 1.2) * (1.2 * mu / R) := by ring
        linarith
      have hsplit_mu : 1.05 * mu / R + 0.02 * mu / R = 1.07 * mu / R := by ring
      dsimp only [x] at hterm hquad hprod_le hmu_x hexp2
      nlinarith

/-- Lemma 2.8 Combes–Thomas contour ray integral bound:
for all `t > 0` and `a > 0`, `∫_0^{1/2} e^{-t s / 4} * (a / (s + a)) ds ≤ 4 / t`. -/
theorem combes_thomas_ray_integral_le {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(t * s / 4)) * (a / (s + a)) ≤ 4 / t := by
  have hcont1 : ContinuousOn (fun s => Real.exp (-(t * s / 4)) * (a / (s + a)))
      (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 4).neg).continuousOn
    · exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
        (fun s hs => by linarith [hs.1])
  have hcont2 : ContinuousOn (fun s => Real.exp (-(t * s / 4))) (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 4).neg).continuousOn
  have hmono : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(t * s / 4)) * (a / (s + a)) ≤
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(t * s / 4)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num)) ?_
    intro s hs
    have hfrac : a / (s + a) ≤ 1 := (div_le_one (by linarith [hs.1])).mpr (by linarith [hs.1])
    nlinarith [Real.exp_pos (-(t * s / 4))]
  have hftc : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(t * s / 4)) =
      (-(4 / t) * Real.exp (-(t * (1 / 2) / 4))) - (-(4 / t) * Real.exp (-(t * 0 / 4))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -(4 / t) * Real.exp (-(t * s / 4))) ?_
      (hcont2.intervalIntegrable_of_Icc (by norm_num))
    intro s _
    have hlin : HasDerivAt (fun x : ℝ => -(t * x / 4)) (-(t / 4)) s := by
      have h1 : HasDerivAt (fun x : ℝ => t * x / 4) (t / 4) s := by
        simpa using ((hasDerivAt_id s).const_mul t).div_const 4
      exact h1.neg
    have hexp := (Real.hasDerivAt_exp (-(t * s / 4))).comp s hlin
    refine (hexp.const_mul (-(4 / t))).congr_deriv ?_
    field_simp [ne_of_gt ht]
  have hbound : (-(4 / t) * Real.exp (-(t * (1 / 2) / 4))) -
      (-(4 / t) * Real.exp (-(t * 0 / 4))) ≤ 4 / t := by
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
    have : 0 < (4 / t) * Real.exp (-(t * (1 / 2) / 4)) := by positivity
    linarith
  linarith

/-- Lemma 2.8 separated-block contraction exponent:
with `ℓ = (40 / (c₀ κ)) log(1/u)`, `κ_R ≥ (3/4) κ`, `δ ≥ (1/2) u^{5/4}`,
we have `δ^{-3/4} e^{-c₀ κ_R ℓ} ≤ 2^{3/4} u^{29 + 1/16}` (absorbing any constant `C` into `u^{25}` for small `u`). -/
theorem combes_thomas_block_contraction {c0 κ κR u δ ℓ : ℝ}
    (hc0 : 0 < c0) (hκ : 0 < κ) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hκR : (3 / 4) * κ ≤ κR)
    (hδ : (1 / 2) * u ^ (5 / 4 : ℝ) ≤ δ)
    (hℓ : ℓ = (40 / (c0 * κ)) * Real.log (1 / u)) :
    δ ^ (-3 / 4 : ℝ) * Real.exp (-(c0 * κR * ℓ)) ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (465 / 16 : ℝ) := by
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hlog : 0 ≤ Real.log (1 / u) := Real.log_nonneg (one_le_div hu0 |>.mpr hu1)
  have hexp_arg : 30 * Real.log (1 / u) ≤ c0 * κR * ℓ := by
    rw [hℓ]
    have hmul : 30 ≤ c0 * κR * (40 / (c0 * κ)) := by
      have hne : c0 * κ ≠ 0 := ne_of_gt (mul_pos hc0 hκ)
      have hEq : c0 * κR * (40 / (c0 * κ)) = 40 * (κR / κ) := by field_simp [hne]
      rw [hEq]
      have : 3 / 4 ≤ κR / κ := (le_div_iff₀ hκ).mpr (by linarith)
      linarith
    nlinarith
  have hexp_le : Real.exp (-(c0 * κR * ℓ)) ≤ u ^ (30 : ℝ) := by
    have h1 : Real.exp (-(c0 * κR * ℓ)) ≤ Real.exp (-(30 * Real.log (1 / u))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(30 * Real.log (1 / u))) = u ^ (30 : ℝ) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.rpow_def_of_pos hu0, mul_comm]
    rwa [h2] at h1
  have hδ_le : δ ^ (-3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (-15 / 16 : ℝ) := by
    have hpow : δ ^ (-3 / 4 : ℝ) ≤ ((1 / 2) * u ^ (5 / 4 : ℝ)) ^ (-3 / 4 : ℝ) := by
      rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring,
        Real.rpow_neg (le_of_lt hδpos), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hδ (by norm_num))
    have heq : ((1 / 2) * u ^ (5 / 4 : ℝ)) ^ (-3 / 4 : ℝ) =
        (2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (-15 / 16 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        one_div, Real.inv_rpow (by norm_num),
        show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring,
        Real.rpow_neg (by norm_num), inv_inv,
        ← Real.rpow_mul (le_of_lt hu0)]
      norm_num
    rwa [heq] at hpow
  calc δ ^ (-3 / 4 : ℝ) * Real.exp (-(c0 * κR * ℓ))
      ≤ ((2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (-15 / 16 : ℝ)) * u ^ (30 : ℝ) :=
        mul_le_mul hδ_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (u ^ (-15 / 16 : ℝ) * u ^ (30 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * u ^ (465 / 16 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num

/-- **Theorem 2.1 (`str:main`) analytic assembly**:
Combining Lemmas 2.4, 2.7, 2.8: if for every `δ > 0`, for all small `u > 0`, all
`W ∈ [(1/2) u^{-9/8}, 2 u^{-5/4}]`, and all large `R`,
`λ₁(T̂_u) ≤ 1 - (1/R) (μ + (λ₁ - δ) u^{2/3} - C_err (u log(1/u) + u² W log(1/u)))`
and `λ₀(T̂_u) ≥ 1`, then for every `ε > 0` there exists `u₀(ε) > 0` such that for every
`u ∈ (0, u₀(ε)]` and `W ∈ [(1/2) u^{-9/8}, 2 u^{-5/4}]`,
`liminf_{R → ∞} (-R log (λ₁(T̂_u) / λ₀(T̂_u))) ≥ μ + (λ₁ - ε) u^{2/3}`! -/
theorem narrow_strip_gap_assembly
    {mGap : ℝ → ℝ → ℝ → ℝ}
    {C_err : ℝ} (hCerr : 0 ≤ C_err)
    (h_from_ims : ∀ δ > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∀ W, (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ W → W ≤ 2 * u ^ (-5 / 4 : ℝ) →
      ∀ᶠ R : ℝ in atTop,
        0 < R ∧
        ∃ lam0 lam1 : ℝ, 1 ≤ lam0 ∧ 0 < lam1 ∧
          mGap u W R = -R * Real.log (lam1 / lam0) ∧
          lam1 ≤ 1 - (1 / R) * (mu + (lambda1 - δ) * u ^ (2 / 3 : ℝ) -
            C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u)))) :
    ∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∀ W, (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ W → W ≤ 2 * u ^ (-5 / 4 : ℝ) →
      ∀ᶠ R : ℝ in atTop, mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ) ≤ mGap u W R := by
  intro ε hε
  obtain ⟨u₁, hu₁_pos, hu₁⟩ := h_from_ims (ε / 2) (by linarith)
  -- Use `table1_margins_vanish`: both `u log(1/u) / u^{2/3}` and `u^{3/4} log(1/u) / u^{2/3}` tend to `0`!
  have hlim1 : Tendsto (fun u : ℝ => u * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_rpow_mul_log_inv_div_two_thirds (α := 1) (by norm_num)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [Real.rpow_one]
  have hlim2 : Tendsto (fun u : ℝ => u ^ (3 / 4 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_log_inv_div_two_thirds (α := 3 / 4) (by norm_num)
  have hcomb : Tendsto (fun u : ℝ =>
      C_err * (u * Real.log (1 / u) / u ^ (2 / 3 : ℝ) +
        2 * (u ^ (3 / 4 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim1.add (hlim2.const_mul 2)).const_mul C_err
  rcases Metric.tendsto_nhdsWithin_nhds.mp hcomb (ε / 2) (by linarith) with ⟨δ₂, hδ₂_pos, hδ₂⟩
  refine ⟨min u₁ (min (δ₂ / 2) (1 / 2)), by positivity, ?_⟩
  intro u hu_pos hu_le W hW_lo hW_hi
  have hu_le1 : u ≤ u₁ := hu_le.trans (min_le_left _ _)
  have hu_lt_δ₂ : u < δ₂ := by
    have : u ≤ δ₂ / 2 := hu_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hu_le_half : u ≤ 1 / 2 := hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_nonneg : 0 ≤ Real.log (1 / u) :=
    Real.log_nonneg ((one_le_div hu_pos).mpr (by linarith))
  have hu23 : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  -- Error bound: `C_err * (u log(1/u) + u² W log(1/u)) ≤ (ε / 2) * u^{2/3}`
  have herr : C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u)) ≤
      (ε / 2) * u ^ (2 / 3 : ℝ) := by
    have hW_term : u ^ 2 * W ≤ 2 * u ^ (3 / 4 : ℝ) := by
      have h1 : u ^ 2 * W ≤ u ^ 2 * (2 * u ^ (-5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_hi (by positivity)
      have h2 : u ^ 2 * (2 * u ^ (-5 / 4 : ℝ)) = 2 * u ^ (3 / 4 : ℝ) := by
        have hsq : u ^ 2 = u ^ (2 : ℝ) := (Real.rpow_two u).symm
        calc u ^ 2 * (2 * u ^ (-5 / 4 : ℝ))
            = 2 * (u ^ (2 : ℝ) * u ^ (-5 / 4 : ℝ)) := by rw [hsq]; ring
          _ = 2 * u ^ ((2 : ℝ) + (-5 / 4 : ℝ)) := by rw [← Real.rpow_add hu_pos]
          _ = 2 * u ^ (3 / 4 : ℝ) := by norm_num
      linarith
    have hdist : dist u 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact hu_lt_δ₂
    have hsmall := hδ₂ hu_pos hdist
    rw [Real.dist_eq, sub_zero] at hsmall
    have hle_abs : C_err * (u * Real.log (1 / u) / u ^ (2 / 3 : ℝ) +
        2 * (u ^ (3 / 4 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ))) ≤ ε / 2 :=
      (le_abs_self _).trans (le_of_lt hsmall)
    have hmul_u23 : C_err * (u * Real.log (1 / u) + 2 * u ^ (3 / 4 : ℝ) * Real.log (1 / u)) ≤
        (ε / 2) * u ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hle_abs (le_of_lt hu23)
      have heq : C_err * (u * Real.log (1 / u) / u ^ (2 / 3 : ℝ) +
          2 * (u ^ (3 / 4 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ))) * u ^ (2 / 3 : ℝ) =
          C_err * (u * Real.log (1 / u) + 2 * u ^ (3 / 4 : ℝ) * Real.log (1 / u)) := by
        field_simp [ne_of_gt hu23]
      linarith
    have hstep : C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u)) ≤
        C_err * (u * Real.log (1 / u) + 2 * u ^ (3 / 4 : ℝ) * Real.log (1 / u)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCerr
      nlinarith
    exact hstep.trans hmul_u23
  let a : ℝ := mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)
  filter_upwards [hu₁ u hu_pos hu_le1 W hW_lo hW_hi, Filter.eventually_gt_atTop (max 1 (|a| + 1))]
    with R hR hR_big
  rcases hR with ⟨hR_pos, lam0, lam1, hlam0, hlam1_pos, hgap, hlam1_le⟩
  have ha_lt_R : a < R := by
    have h1 : |a| + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR_big
    linarith [le_abs_self a]
  have hlam1_a : lam1 ≤ 1 - a / R := by
    have hsub : a ≤ mu + (lambda1 - ε / 2) * u ^ (2 / 3 : ℝ) -
        C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u)) := by
      dsimp only [a]; linarith
    have hdiv : a / R ≤ (1 / R) * (mu + (lambda1 - ε / 2) * u ^ (2 / 3 : ℝ) -
        C_err * (u * Real.log (1 / u) + u ^ 2 * W * Real.log (1 / u))) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsub (le_of_lt hR_pos)
    linarith
  have hdiv_le : lam1 / lam0 ≤ 1 - a / R := by
    calc lam1 / lam0 ≤ lam1 / 1 := div_le_div_of_nonneg_left (le_of_lt hlam1_pos) zero_lt_one hlam0
      _ = lam1 := div_one _
      _ ≤ 1 - a / R := hlam1_a
  have hlog_le : Real.log (lam1 / lam0) ≤ Real.log (1 - a / R) :=
    Real.log_le_log (div_pos hlam1_pos (by linarith)) hdiv_le
  have hneg := neg_mul_log_one_sub_div_ge hR_pos ha_lt_R
  rw [hgap]
  nlinarith

end IsingAiryLowerBound.Proofs
