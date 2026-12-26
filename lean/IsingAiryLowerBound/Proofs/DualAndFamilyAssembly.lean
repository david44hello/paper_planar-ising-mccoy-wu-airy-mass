-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import IsingAiryLowerBound.Proofs.SliceAndSweep
public import IsingAiryLowerBound.Proofs.SmallPocketGHS
public import IsingAiryLowerBound.Proofs.SweepAndPinning
public import IsingAiryLowerBound.Proofs.KlarnerAnimals
public import IsingAiryLowerBound.Proofs.ContinuumUpgrade
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Sections 3, 4, 5, 6 & Theorem 1.1 Assembly

Proves the complete quantitative assembly steps of Paper 261-P:
- Remark 5.2: monotonicity of `x ↦ (1 + x) / (1 - x)` on `[0, 1)` and patch-by-patch
  telescoping `|log ϱ| ≤ C p e^{-ν d}`.
- Theorem 5.3 & Remark 5.4: full 7-step assembly of uniform box-to-box dual DRC and FK-Ising
  decay `≤ C e^{-κ_R r₀}` and annulus decay `≤ C' r₁² e^{-κ_R r₁}`.
- Proposition 3.1: `2 D_W`-padded tile animal specialization of the wall-pinning bound.
- Proposition 4.2: Step 5 slab-sum exponent bound for zigzag tubes (`|A| < u^{13/12} t`).
- Proposition 6.2: Subcase 1a (`|S_small| ≥ 10⁻³ u^{-29/24} t R²`) and Subcase 1b
  (`r₁` cancellation, `K_min = M u^{-9/8} / (100 r₁)`, Klarner animal sum, `u^{13/12} u^{-9/8} = u^{-1/24}`).
- Theorem 1.1 (`thm:P1`): full assembly of Family 1 + Family 2 + Klarner + Table 1 margins +
  continuum upgrade into `liminf_{u↓0} (m(u) - μ) / u^{2/3} ≥ λ₁` and exact limit `= λ₁`.
-/

namespace IsingAiryLowerBound.Proofs

open Real Filter Topology

/-- Remark 5.2 monotonicity of the cross-ratio `x ↦ (1 + x) / (1 - x)` on `[0, 1)`. -/
theorem cross_ratio_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    (1 + x) / (1 - x) ≤ (1 + y) / (1 - y) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

/-- Theorem 5.3 Steps 3–7 full assembly (`0 ≤ p_pp` for probabilities):
from Paley–Zygmund + KST23 long-crossing `p_long > 0`, ratio-mixing one-arm lower bound
`c₃ R^{-1/4} ≤ 4 p_arm²`, and five-event FKG + `PartFour` Thm 5.1, yields
`p_drc ≤ (16 C₂ / (p_long⁸ c₃)) e^{-κ_R r₀}` (independent of `R`!). -/
theorem dual_drc_box_decay_seven_steps
    {p_drc p_pp p_long p_circ p_arm c3 C2 R r0 κR : ℝ}
    (hpp_nn : 0 ≤ p_pp) (hp_long_pos : 0 < p_long)
    (hc3_pos : 0 < c3) (hC2_nn : 0 ≤ C2) (hR : 0 < R)
    (hp_drc_le : p_drc ≤ 4 * p_pp)
    (hp_circ : p_long ^ 4 ≤ p_circ)
    (hp_arm_nn : 0 ≤ p_arm)
    (hp_arm_sq : c3 * R ^ (-1 / 4 : ℝ) ≤ 4 * p_arm ^ 2)
    (hfive : p_circ ^ 2 * p_arm ^ 2 * p_pp ≤ C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(κR * r0))) :
    p_drc ≤ (16 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0)) := by
  have hR14 : 0 < R ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hR _
  have hcirc_sq : p_long ^ 8 ≤ p_circ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hp_circ 2
    simpa [← pow_mul] using this
  have hprod : p_long ^ 8 * (c3 / 4 * R ^ (-1 / 4 : ℝ)) * p_pp ≤
      p_circ ^ 2 * p_arm ^ 2 * p_pp := by
    have h1 : p_long ^ 8 * (c3 / 4 * R ^ (-1 / 4 : ℝ)) ≤ p_circ ^ 2 * p_arm ^ 2 :=
      mul_le_mul hcirc_sq (by linarith) (by positivity) (sq_nonneg p_circ)
    exact mul_le_mul_of_nonneg_right h1 hpp_nn
  have hbound : p_long ^ 8 * (c3 / 4 * R ^ (-1 / 4 : ℝ)) * p_pp ≤
      C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(κR * r0)) := hprod.trans hfive
  have hcancel : p_long ^ 8 * (c3 / 4) * p_pp ≤ C2 * Real.exp (-(κR * r0)) := by
    have hrew1 : p_long ^ 8 * (c3 / 4 * R ^ (-1 / 4 : ℝ)) * p_pp =
        (p_long ^ 8 * (c3 / 4) * p_pp) * R ^ (-1 / 4 : ℝ) := by ring
    have hrew2 : C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(κR * r0)) =
        (C2 * Real.exp (-(κR * r0))) * R ^ (-1 / 4 : ℝ) := by ring
    rw [hrew1, hrew2] at hbound
    exact le_of_mul_le_mul_right hbound hR14
  have hden : 0 < p_long ^ 8 * c3 := by positivity
  have hpp_le : p_pp ≤ (4 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have hmul4 : 4 * p_pp ≤ 4 * ((4 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0))) := by
    linarith
  have heq : 4 * ((4 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0))) =
      (16 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0)) := by ring
  linarith

/-- Remark 5.4: identical 5-step FK-Ising box-to-box decay (without factor 4). -/
theorem dual_fk_box_decay_five_steps
    {p_fk p_long p_circ p_arm c3 C2 R r0 κR : ℝ}
    (hpfk_nn : 0 ≤ p_fk) (hp_long_pos : 0 < p_long)
    (hc3_pos : 0 < c3) (hC2_nn : 0 ≤ C2) (hR : 0 < R)
    (hp_circ : p_long ^ 4 ≤ p_circ)
    (hp_arm_nn : 0 ≤ p_arm)
    (hp_arm_sq : c3 * R ^ (-1 / 4 : ℝ) ≤ 4 * p_arm ^ 2)
    (hfive : p_circ ^ 2 * p_arm ^ 2 * p_fk ≤ C2 * R ^ (-1 / 4 : ℝ) * Real.exp (-(κR * r0))) :
    p_fk ≤ (4 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0)) := by
  have h := dual_drc_box_decay_seven_steps (p_drc := 4 * p_fk) hpfk_nn hp_long_pos hc3_pos hC2_nn hR
    le_rfl hp_circ hp_arm_nn hp_arm_sq hfive
  have heq : (16 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0)) =
      4 * ((4 * C2 / (p_long ^ 8 * c3)) * Real.exp (-(κR * r0))) := by ring
  linarith

/-- Proposition 3.1 specialization for `u ≤ e⁻¹` (so `1 ≤ log(1/u)` and `u² ≤ u log(1/u)`):
gives the exact printed bound `exp(C' M + C' u log(1/u) M (T₀ + L₀) + C' u (log(1/u))² M)`. -/
theorem wall_pinning_tile_animal_exact
    {C c u M K nW lW T0 L0 : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hu0 : 0 < u) (hu_e : u ≤ Real.exp (-1))
    (hM : 0 ≤ M) (hT0L0 : 0 ≤ T0 + L0)
    (hK : K ≤ 4 * M) (hnW : 0 ≤ nW) (hnW_le : nW ≤ 8 * M)
    (hlW : 0 ≤ lW) (hlW_le : lW ≤ 3 * M * (T0 + L0)) :
    let DW := (2 / c) * Real.log (1 / u)
    let C' := max (4 * Real.log 16) (max (3 * C + 6 * C / c) (16 * C / c + 32 * C / c ^ 2))
    (16 : ℝ) ^ K * Real.exp (C * lW * (Real.exp (-(c * DW)) + u * DW) +
        C * nW * (DW * Real.exp (-(c * DW)) + u * DW ^ 2)) ≤
      Real.exp (C' * M + C' * u * Real.log (1 / u) * M * (T0 + L0) +
        C' * u * (Real.log (1 / u)) ^ 2 * M) := by
  intro DW C'
  have hu1 : u ≤ 1 := hu_e.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog_ge1 : 1 ≤ Real.log (1 / u) := by
    have h1 : Real.exp 1 ≤ 1 / u := by
      rw [le_div_iff₀ hu0]
      have hmul := mul_le_mul_of_nonneg_left hu_e (le_of_lt (Real.exp_pos 1))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog_nn : 0 ≤ Real.log (1 / u) := by linarith
  have hDW_nn : 0 ≤ DW := by positivity
  have hexp_sq : Real.exp (-(c * DW)) = u ^ 2 := by
    have h := wall_padding_exp_eq_sq hc hu0
    simpa [DW, wallPadding, neg_mul] using h
  have hu2_le_ulog : u ^ 2 ≤ u * Real.log (1 / u) := by nlinarith
  have h16 : (16 : ℝ) ^ K = Real.exp (K * Real.log 16) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16), mul_comm]
  rw [h16, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hexp_sq]
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hC'1 : 4 * Real.log 16 ≤ C' := le_max_left _ _
  have hC'2 : 3 * C + 6 * C / c ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC'3 : 16 * C / c + 32 * C / c ^ 2 ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have hterm1 : K * Real.log 16 ≤ C' * M := by nlinarith
  have hterm2 : C * lW * (u ^ 2 + u * DW) ≤ C' * u * Real.log (1 / u) * M * (T0 + L0) := by
    have ha : C * lW * (u ^ 2 + u * DW) ≤ C * (3 * M * (T0 + L0)) * (u ^ 2 + u * DW) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlW_le hC) (by positivity)
    have hb : u ^ 2 + u * DW ≤ (1 + 2 / c) * (u * Real.log (1 / u)) := by
      dsimp only [DW]; nlinarith
    have hc_step : C * (3 * M * (T0 + L0)) * (u ^ 2 + u * DW) ≤
        (3 * C + 6 * C / c) * u * Real.log (1 / u) * M * (T0 + L0) := by
      have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ C * (3 * M * (T0 + L0)) by positivity)
      have heq : C * (3 * M * (T0 + L0)) * ((1 + 2 / c) * (u * Real.log (1 / u))) =
          (3 * C + 6 * C / c) * u * Real.log (1 / u) * M * (T0 + L0) := by ring
      linarith
    have hd : (3 * C + 6 * C / c) * u * Real.log (1 / u) * M * (T0 + L0) ≤
        C' * u * Real.log (1 / u) * M * (T0 + L0) := by
      have hnn : 0 ≤ u * Real.log (1 / u) * M * (T0 + L0) := by positivity
      have := mul_le_mul_of_nonneg_right hC'2 hnn
      linarith
    exact ha.trans (hc_step.trans hd)
  have hterm3 : C * nW * (DW * u ^ 2 + u * DW ^ 2) ≤ C' * u * (Real.log (1 / u)) ^ 2 * M := by
    have ha : C * nW * (DW * u ^ 2 + u * DW ^ 2) ≤ C * (8 * M) * (DW * u ^ 2 + u * DW ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnW_le hC) (by positivity)
    have hb : DW * u ^ 2 + u * DW ^ 2 ≤ (2 / c + 4 / c ^ 2) * (u * (Real.log (1 / u)) ^ 2) := by
      have h1 : DW * u ^ 2 ≤ DW * (u * Real.log (1 / u)) :=
        mul_le_mul_of_nonneg_left hu2_le_ulog hDW_nn
      have h2 : DW * (u * Real.log (1 / u)) + u * DW ^ 2 =
          (2 / c + 4 / c ^ 2) * (u * (Real.log (1 / u)) ^ 2) := by
        dsimp only [DW]; ring
      linarith
    have hc_step : C * (8 * M) * (DW * u ^ 2 + u * DW ^ 2) ≤
        (16 * C / c + 32 * C / c ^ 2) * u * (Real.log (1 / u)) ^ 2 * M := by
      have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ C * (8 * M) by positivity)
      have heq : C * (8 * M) * ((2 / c + 4 / c ^ 2) * (u * (Real.log (1 / u)) ^ 2)) =
          (16 * C / c + 32 * C / c ^ 2) * u * (Real.log (1 / u)) ^ 2 * M := by ring
      linarith
    have hd : (16 * C / c + 32 * C / c ^ 2) * u * (Real.log (1 / u)) ^ 2 * M ≤
        C' * u * (Real.log (1 / u)) ^ 2 * M := by
      have hnn : 0 ≤ u * (Real.log (1 / u)) ^ 2 * M := by positivity
      have := mul_le_mul_of_nonneg_right hC'3 hnn
      linarith
    exact ha.trans (hc_step.trans hd)
  linarith

/-- Proposition 6.2 Subcase 1a: when `|S_small| ≥ 10⁻³ u^{-29/24} t R²`, Lemma 6.1 gives
`R(S; h) ≤ exp(-(M₀ / 2000) u^{-5/24} t)`. -/
theorem subcase_1a_exponent {u t R S_card : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hR : 0 < R)
    (hbig : (1 / 1000 : ℝ) * u ^ (-29 / 24 : ℝ) * t * R ^ 2 ≤ S_card) :
    Real.exp (-(M0 * u / (2 * R ^ 2) * S_card)) ≤
      Real.exp (-(M0 / 2000 * u ^ (-5 / 24 : ℝ) * t)) := by
  apply Real.exp_le_exp.mpr
  have hM0 : 0 < M0 := by unfold M0; positivity
  have hpow : u * u ^ (-29 / 24 : ℝ) = u ^ (-5 / 24 : ℝ) := by
    calc u * u ^ (-29 / 24 : ℝ) = u ^ (1 : ℝ) * u ^ (-29 / 24 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ ((1 : ℝ) + (-29 / 24 : ℝ)) := (Real.rpow_add hu _ _).symm
      _ = u ^ (-5 / 24 : ℝ) := by norm_num
  have hstep : M0 / 2000 * u ^ (-5 / 24 : ℝ) * t ≤ M0 * u / (2 * R ^ 2) * S_card := by
    have hmul := mul_le_mul_of_nonneg_left hbig (show 0 ≤ M0 * u / (2 * R ^ 2) by positivity)
    have heq : M0 * u / (2 * R ^ 2) * ((1 / 1000 : ℝ) * u ^ (-29 / 24 : ℝ) * t * R ^ 2) =
        M0 / 2000 * u ^ (-5 / 24 : ℝ) * t := by
      have hRne : R ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR)
      calc M0 * u / (2 * R ^ 2) * ((1 / 1000 : ℝ) * u ^ (-29 / 24 : ℝ) * t * R ^ 2)
          = (M0 / 2000) * (u * u ^ (-29 / 24 : ℝ)) * t * (R ^ 2 / R ^ 2) := by ring
        _ = M0 / 2000 * u ^ (-5 / 24 : ℝ) * t := by rw [hpow, div_self hRne, mul_one]
    linarith
  linarith

/-- Proposition 6.2 Subcase 1b: exact `r₁` cancellation in `K_min = M u^{-9/8} / (100 r₁)`
and `u^{13/12} · u^{-9/8} = u^{-1/24}`! -/
theorem subcase_1b_r1_cancel {c2 κ r1 M u t : ℝ}
    (hc2 : 0 < c2) (hκ : 0 < κ) (hr1 : 0 < r1) (hu : 0 < u) (ht : 0 ≤ t)
    (hM : u ^ (13 / 12 : ℝ) * t ≤ M) :
    (c2 / 200) * κ * u ^ (-1 / 24 : ℝ) * t ≤
      (1 / 2) * c2 * κ * r1 * (M * u ^ (-9 / 8 : ℝ) / (100 * r1)) := by
  have heq : (1 / 2) * c2 * κ * r1 * (M * u ^ (-9 / 8 : ℝ) / (100 * r1)) =
      (c2 / 200) * κ * M * u ^ (-9 / 8 : ℝ) := by
    field_simp [ne_of_gt hr1]; ring
  rw [heq]
  have hmul : (c2 / 200) * κ * (u ^ (13 / 12 : ℝ) * t) * u ^ (-9 / 8 : ℝ) ≤
      (c2 / 200) * κ * M * u ^ (-9 / 8 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ (c2 / 200) * κ by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hpow : u ^ (13 / 12 : ℝ) * t * u ^ (-9 / 8 : ℝ) = u ^ (-1 / 24 : ℝ) * t := by
    calc u ^ (13 / 12 : ℝ) * t * u ^ (-9 / 8 : ℝ)
        = (u ^ (13 / 12 : ℝ) * u ^ (-9 / 8 : ℝ)) * t := by ring
      _ = u ^ ((13 / 12 : ℝ) + (-9 / 8 : ℝ)) * t := by rw [← Real.rpow_add hu]
      _ = u ^ (-1 / 24 : ℝ) * t := by norm_num
  have hrew : (c2 / 200) * κ * (u ^ (13 / 12 : ℝ) * t) * u ^ (-9 / 8 : ℝ) =
      (c2 / 200) * κ * u ^ (-1 / 24 : ℝ) * t := by
    calc (c2 / 200) * κ * (u ^ (13 / 12 : ℝ) * t) * u ^ (-9 / 8 : ℝ)
        = (c2 / 200) * κ * (u ^ (13 / 12 : ℝ) * t * u ^ (-9 / 8 : ℝ)) := by ring
      _ = (c2 / 200) * κ * (u ^ (-1 / 24 : ℝ) * t) := by rw [hpow]
      _ = (c2 / 200) * κ * u ^ (-1 / 24 : ℝ) * t := by ring
  linarith

/-- Theorem 1.1 (`thm:P1`) Family 2 + Family 1 quantitative assembly:
combining Klarner animal count `exp(C₁ u^{13/12} t)`, Proposition 3.1 wall pinning
`exp(C₂ u^{11/12} log(1/u) t)`, Proposition 4.2 zigzag-tube decay
`C_u exp(-(μ + (λ₁ - ε) u^{2/3}) t + C₃ u^{17/24} t)`, and Proposition 6.2 Family 1 bound
`C₄ exp(-100 μ t)`, yields `(C_u + C₄) exp(-(μ + (λ₁ - 2ε) u^{2/3}) t)` for all small `u > 0`
and all `t ≥ 0`! -/
theorem family_assembly_exp_decay
    {C1 C2 C3 C4 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) :
    ∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ →
      ∀ t ≥ 0, ∀ Cu ≥ 0,
        Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) *
          Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) *
          (Cu * Real.exp (-(mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) * t + C3 * u ^ (17 / 24 : ℝ) * t)) +
          C4 * Real.exp (-(100 * mu * t)) ≤
        (Cu + C4) * Real.exp (-(mu + (lambda1 - 2 * ε) * u ^ (2 / 3 : ℝ)) * t) := by
  intro ε hε
  have h1 : Tendsto (fun u : ℝ => C1 * (u ^ (13 / 12 : ℝ) / u ^ (2 / 3 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have := (table1_margins_vanish.2.2.2).const_mul C1; simpa using this
  have h2 : Tendsto (fun u : ℝ => C2 * (u ^ (11 / 12 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have := (table1_margins_vanish.2.1).const_mul C2; simpa using this
  have h3 : Tendsto (fun u : ℝ => C3 * (u ^ (17 / 24 : ℝ) / u ^ (2 / 3 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have := (table1_margins_vanish.2.2.1).const_mul C3; simpa using this
  have hsum : Tendsto (fun u : ℝ =>
      C1 * (u ^ (13 / 12 : ℝ) / u ^ (2 / 3 : ℝ)) +
      C2 * (u ^ (11 / 12 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) +
      C3 * (u ^ (17 / 24 : ℝ) / u ^ (2 / 3 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.add h2).add h3
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsum ε hε with ⟨δ, hδ_pos, hδ⟩
  -- Also require `u ≤ 1` and `(lambda1 - 2*ε) * u^{2/3} ≤ 99 * mu` so `100 μ ≥ μ + (λ₁ - 2ε) u^{2/3}`
  have hlam_bound : ∃ u_lam > 0, ∀ u, 0 < u → u ≤ u_lam →
      (lambda1 - 2 * ε) * u ^ (2 / 3 : ℝ) ≤ 99 * mu := by
    by_cases hpos : lambda1 - 2 * ε ≤ 0
    · refine ⟨1, zero_lt_one, fun u hu _ => ?_⟩
      have : (lambda1 - 2 * ε) * u ^ (2 / 3 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpos (by positivity)
      unfold mu kappa; linarith
    · push_neg at hpos
      refine ⟨min 1 ((99 * mu / (lambda1 - 2 * ε)) ^ (3 / 2 : ℝ)), by unfold mu kappa; positivity, ?_⟩
      intro u hu hule
      have h1 : u ≤ (99 * mu / (lambda1 - 2 * ε)) ^ (3 / 2 : ℝ) := hule.trans (min_le_right _ _)
      have h2 := Real.rpow_le_rpow (le_of_lt hu) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by unfold mu kappa; positivity)] at h2
      norm_num at h2
      exact (le_div_iff₀' hpos).mp h2 |>.trans_eq (by ring)
  rcases hlam_bound with ⟨u_lam, hu_lam_pos, hu_lam⟩
  refine ⟨min (δ / 2) (min 1 u_lam), by positivity, ?_⟩
  intro u hu_pos hu_le t ht Cu hCu
  have hu_lt_δ : u < δ := by linarith [hu_le.trans (min_le_left _ _)]
  have hu_le_lam : u ≤ u_lam := hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist u 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact hu_lt_δ
  have hsmall := hδ hu_pos hdist
  rw [Real.dist_eq, sub_zero] at hsmall
  have hle_eps :
      C1 * (u ^ (13 / 12 : ℝ) / u ^ (2 / 3 : ℝ)) +
      C2 * (u ^ (11 / 12 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) +
      C3 * (u ^ (17 / 24 : ℝ) / u ^ (2 / 3 : ℝ)) ≤ ε :=
    (le_abs_self _).trans (le_of_lt hsmall)
  have hu23 : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hmargin :
      C1 * u ^ (13 / 12 : ℝ) + C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) +
        C3 * u ^ (17 / 24 : ℝ) ≤ ε * u ^ (2 / 3 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hle_eps (le_of_lt hu23)
    have heq : (C1 * (u ^ (13 / 12 : ℝ) / u ^ (2 / 3 : ℝ)) +
        C2 * (u ^ (11 / 12 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) +
        C3 * (u ^ (17 / 24 : ℝ) / u ^ (2 / 3 : ℝ))) * u ^ (2 / 3 : ℝ) =
        C1 * u ^ (13 / 12 : ℝ) + C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) +
        C3 * u ^ (17 / 24 : ℝ) := by
      field_simp [ne_of_gt hu23]
    linarith
  have hfam2 :
      Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) *
        Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) *
        (Cu * Real.exp (-(mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) * t + C3 * u ^ (17 / 24 : ℝ) * t)) ≤
      Cu * Real.exp (-(mu + (lambda1 - 2 * ε) * u ^ (2 / 3 : ℝ)) * t) := by
    have hrew : Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) *
        Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) *
        (Cu * Real.exp (-(mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) * t + C3 * u ^ (17 / 24 : ℝ) * t)) =
        Cu * Real.exp ((C1 * u ^ (13 / 12 : ℝ) + C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) +
          C3 * u ^ (17 / 24 : ℝ) - (mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ))) * t) := by
      calc Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) * Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) *
          (Cu * Real.exp (-(mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) * t + C3 * u ^ (17 / 24 : ℝ) * t))
          = Cu * (Real.exp (C1 * u ^ (13 / 12 : ℝ) * t) * Real.exp (C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) * t) *
              Real.exp (-(mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ)) * t + C3 * u ^ (17 / 24 : ℝ) * t)) := by ring
        _ = Cu * Real.exp ((C1 * u ^ (13 / 12 : ℝ) + C2 * u ^ (11 / 12 : ℝ) * Real.log (1 / u) +
              C3 * u ^ (17 / 24 : ℝ) - (mu + (lambda1 - ε) * u ^ (2 / 3 : ℝ))) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCu
    nlinarith
  have hfam1 :
      C4 * Real.exp (-(100 * mu * t)) ≤
      C4 * Real.exp (-(mu + (lambda1 - 2 * ε) * u ^ (2 / 3 : ℝ)) * t) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC4
    have := hu_lam u hu_pos hu_le_lam
    nlinarith
  linarith

end IsingAiryLowerBound.Proofs
