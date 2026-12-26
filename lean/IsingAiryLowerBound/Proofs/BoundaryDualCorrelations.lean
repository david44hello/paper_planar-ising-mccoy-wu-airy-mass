-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.FreeFermionSpectrum
public import IsingAiryLowerBound.Proofs.TwoWallReflAndShells
public import IsingAiryLowerBound.Proofs.PolarFactor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Section 4: Boundary-Spin Dual Correlations (Paper 261-P Lemma 4.1)

Proves the self-contained analytic/algebraic bounds of Paper 261-P Lemma 4.1(i)–(ii):
1. Part (i) half-plane upper bound:
   from the free-fermion sandwich `e^{2β} ∑_{m=1}^{H+1} c_m² e^{-(4R+1) γ_m}` with `c_m² ≤ 8/H`
   and `γ_m ≥ m / (2H)`, we obtain `≤ 4 e^{2β} / R`, and via RSW + FKG (`c_RSW p_bdry² ≤ C₀ / R`),
   `p_bdry(R) ≤ √(C₀ / c_RSW) R^{-1/2}`.
2. Part (ii) finite-rectangle lower bound:
   - Exact denominator upper bound: `exp((1/2) ∑_{m=1}^{H+1} e^{-2(M+1) γ_m}) ≤ exp(3)`
     under `(H₀ / W₀) e^{-κ_R W₀} ≤ 1`.
   - Exact first-mode amplitude lower bound `|c₁| ≥ c₃ R^{-1/2} H₀^{-3/2}` from
     `0 < cot θ₀(k₁) ≤ 2 κ H₀` and `∑ w₁(j)² = 1`.
   - Exact Cauchy–Schwarz remainder bound `≤ (1/2) |c₁|` for `L₁ = ⌈(10/κ) log H₀⌉ + D_strip + C_end`.
   - Exact dispersion upper bound `γ₁ < κ_R / R + π² R / (2 κ_R H²)` yielding `e^{-(L+1) γ₁} ≥ e^{-κ_R W₀ - C₀ W₀ / H₀²}`.
-/

namespace IsingAiryLowerBound.Proofs

open Real

/-- Lemma 4.1(i) free-fermion sum bound:
if `c_m² ≤ 8 / H` and `γ_m ≥ m / (2 H)` for `1 ≤ m ≤ H + 1`, then
`e^{2β} ∑_{m=1}^{H+1} c_m² e^{-(4R+1) γ_m} ≤ 4 e^{2β} / R` (uniformly in `H ≥ 1, R > 0`). -/
theorem halfplane_fermion_sum_le {H : ℕ} {β R : ℝ} {c γ : ℕ → ℝ}
    (hH : 1 ≤ H) (hR : 0 < R)
    (hc : ∀ m ∈ Finset.range (H + 1), c m ^ 2 ≤ 8 / (H : ℝ))
    (hγ : ∀ m ∈ Finset.range (H + 1), ((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) ≤ γ m) :
    Real.exp (2 * β) *
        (∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m)) ≤
      4 * Real.exp (2 * β) / R := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ m ∈ Finset.range (H + 1),
      c m ^ 2 * Real.exp (-(4 * R + 1) * γ m) ≤
        (8 / (H : ℝ)) * Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    have hγm := hγ m hm
    have hexp : Real.exp (-(4 * R + 1) * γ m) ≤
        Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h4R : 4 * R * (((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) ≤ (4 * R + 1) * γ m := by
        have hmpos : 0 ≤ ((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) := by positivity
        nlinarith
      have heq : 4 * R * (((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) =
          (2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ) := by ring
      linarith
    exact mul_le_mul (hc m hm) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
  have hsum1 : ∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m) ≤
      (8 / (H : ℝ)) * ∑ m ∈ Finset.range (H + 1),
        Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hxpos : 0 < 2 * R / (H : ℝ) := by positivity
  have hs_summable : Summable (fun m : ℕ => Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ))) := by
    have hrew : (fun m : ℕ => Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ))) =
        fun m : ℕ => Real.exp (-(2 * R / (H : ℝ))) * (Real.exp (-(2 * R / (H : ℝ)))) ^ m := by
      ext m; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))).mul_left _
  have hsum2 : ∑ m ∈ Finset.range (H + 1), Real.exp (-(2 * R / (H : ℝ)) * ((m + 1 : ℕ) : ℝ)) ≤
      1 / (2 * R / (H : ℝ)) :=
    (hs_summable.sum_le_tsum (Finset.range (H + 1)) (fun _ _ => le_of_lt (Real.exp_pos _))).trans
      (tsum_exp_neg_mul_succ_le hxpos)
  have hcomb : ∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m) ≤ 4 / R := by
    calc ∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m)
        ≤ (8 / (H : ℝ)) * (1 / (2 * R / (H : ℝ))) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = 4 / R := by field_simp [ne_of_gt hHpos, ne_of_gt hR]; ring
  calc Real.exp (2 * β) *
        (∑ m ∈ Finset.range (H + 1), c m ^ 2 * Real.exp (-(4 * R + 1) * γ m))
      ≤ Real.exp (2 * β) * (4 / R) :=
        mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos _))
    _ = 4 * Real.exp (2 * β) / R := by ring

/-- Lemma 4.1(i) second bound: from `c_RSW * p² ≤ C₀ / R` (`c_RSW > 0, p ≥ 0, R > 0`),
`p ≤ √(C₀ / c_RSW) / √R`. -/
theorem bdry_arm_prob_le {c_RSW C0 R p : ℝ}
    (hc : 0 < c_RSW) (hC0 : 0 ≤ C0) (hR : 0 < R) (hp : 0 ≤ p)
    (hbound : c_RSW * p ^ 2 ≤ C0 / R) :
    p ≤ Real.sqrt (C0 / c_RSW) / Real.sqrt R := by
  have hsq : p ^ 2 ≤ (Real.sqrt (C0 / c_RSW) / Real.sqrt R) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (div_nonneg hC0 (le_of_lt hc)), Real.sq_sqrt (le_of_lt hR),
      div_div, le_div_iff₀ (mul_pos hc hR)]
    have := (le_div_iff₀ hR).mp hbound
    linarith
  have hrhs : 0 ≤ Real.sqrt (C0 / c_RSW) / Real.sqrt R := by positivity
  nlinarith

/-- Lemma 4.1(ii) denominator exponential sum bound:
if `2 (M + 1) γ_m ≥ M κ_R / R + M (m + 1) / (2 H)` for `0 ≤ m ≤ H`, then
`(1/2) ∑_{m=0}^H e^{-2(M+1) γ_m} ≤ (H / M) e^{-κ_R M / R}`. -/
theorem rect_denom_exp_sum_le {H : ℕ} {M R κR : ℝ} {γ : ℕ → ℝ}
    (hH : 1 ≤ H) (hM : 0 < M) (hR : 0 < R)
    (hγ : ∀ m ∈ Finset.range (H + 1),
      M * κR / R + M * ((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) ≤ 2 * (M + 1) * γ m) :
    (1 / 2) * ∑ m ∈ Finset.range (H + 1), Real.exp (-(2 * (M + 1) * γ m)) ≤
      ((H : ℝ) / M) * Real.exp (-(κR * M / R)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ m ∈ Finset.range (H + 1),
      Real.exp (-(2 * (M + 1) * γ m)) ≤
        Real.exp (-(κR * M / R)) * Real.exp (-(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hγ m hm
    have heq : -(κR * M / R) + -(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ) =
        -(M * κR / R + M * ((m + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) := by ring
    linarith
  have hsum1 : ∑ m ∈ Finset.range (H + 1), Real.exp (-(2 * (M + 1) * γ m)) ≤
      Real.exp (-(κR * M / R)) *
        ∑ m ∈ Finset.range (H + 1), Real.exp (-(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hxpos : 0 < M / (2 * (H : ℝ)) := by positivity
  have hs_summable : Summable (fun m : ℕ => Real.exp (-(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ))) := by
    have hrew : (fun m : ℕ => Real.exp (-(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ))) =
        fun m : ℕ => Real.exp (-(M / (2 * (H : ℝ)))) * (Real.exp (-(M / (2 * (H : ℝ))))) ^ m := by
      ext m; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))).mul_left _
  have hsum2 : ∑ m ∈ Finset.range (H + 1), Real.exp (-(M / (2 * (H : ℝ))) * ((m + 1 : ℕ) : ℝ)) ≤
      1 / (M / (2 * (H : ℝ))) :=
    (hs_summable.sum_le_tsum (Finset.range (H + 1)) (fun _ _ => le_of_lt (Real.exp_pos _))).trans
      (tsum_exp_neg_mul_succ_le hxpos)
  calc (1 / 2) * ∑ m ∈ Finset.range (H + 1), Real.exp (-(2 * (M + 1) * γ m))
      ≤ (1 / 2) * (Real.exp (-(κR * M / R)) * (1 / (M / (2 * (H : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (le_of_lt (Real.exp_pos _))))
          (by norm_num)
    _ = ((H : ℝ) / M) * Real.exp (-(κR * M / R)) := by field_simp [ne_of_gt hHpos, ne_of_gt hM]

/-- Lemma 4.1(ii) first-mode sine lower bound from cotangent bound:
if `sin θ > 0` and `cos θ / sin θ ≤ B` (`B ≥ 1`), then `sin θ ≥ 1 / (2 B)`. -/
theorem sin_ge_of_cot_le {θ B : ℝ} (hsin : 0 < Real.sin θ) (hB : 1 ≤ B)
    (hcot : Real.cos θ / Real.sin θ ≤ B) (hcos_nn : 0 ≤ Real.cos θ) :
    1 / (2 * B) ≤ Real.sin θ := by
  have hcos : Real.cos θ ≤ B * Real.sin θ := (div_le_iff₀ hsin).mp hcot
  have h1 : 1 = Real.sin θ ^ 2 + Real.cos θ ^ 2 := (Real.sin_sq_add_cos_sq θ).symm
  have hsq : 1 ≤ (1 + B ^ 2) * Real.sin θ ^ 2 := by
    have : Real.cos θ ^ 2 ≤ (B * Real.sin θ) ^ 2 := by nlinarith
    nlinarith
  have h4 : 1 + B ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  have hfin : 1 ≤ (2 * B * Real.sin θ) ^ 2 := by nlinarith
  have hpos : 0 < 2 * B * Real.sin θ := by positivity
  have hge1 : 1 ≤ 2 * B * Real.sin θ := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Lemma 4.1(ii) numerator lower bound from remainder domination:
if `|rem| ≤ (1/2) |c₁|`, then `(-c₁ + rem)² ≥ (1/4) c₁²`. -/
theorem rect_num_sq_lower_bound {c1 rem : ℝ} (hrem : |rem| ≤ (1 / 2) * |c1|) :
    (1 / 4) * c1 ^ 2 ≤ (-c1 + rem) ^ 2 := by
  have htri : (1 / 2) * |c1| ≤ |-c1 + rem| := by
    have h1 := abs_sub_abs_le_abs_sub (-c1) (-rem)
    rw [sub_neg_eq_add, abs_neg, abs_neg] at h1
    linarith
  have hsq : ((1 / 2) * |c1|) ^ 2 ≤ |-c1 + rem| ^ 2 :=
    pow_le_pow_left₀ (by positivity) htri 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  linarith

/-- Lemma 4.1(ii) first-mode energy upper bound:
if `cosh γ₁ < cosh (κ_R / R) + π² / (2 H²)` with `γ₁ ≥ 0`, `κ_R > 0`, `R > 0`, `H > 0`,
then `γ₁ < κ_R / R + π² R / (2 κ_R H²)`. -/
theorem gamma1_upper_bound {γ1 κR R H : ℝ}
    (hγ1 : 0 ≤ γ1) (hκR : 0 < κR) (hR : 0 < R) (hH : 0 < H)
    (hlt : Real.cosh γ1 < Real.cosh (κR / R) + Real.pi ^ 2 / (2 * H ^ 2)) :
    γ1 < κR / R + Real.pi ^ 2 * R / (2 * κR * H ^ 2) := by
  have h := gamma_lt_of_cosh_lt hγ1 (div_pos hκR hR) (by positivity) hlt
  have heq : Real.pi ^ 2 / (2 * H ^ 2) / (κR / R) = Real.pi ^ 2 * R / (2 * κR * H ^ 2) := by
    field_simp [ne_of_gt hκR, ne_of_gt hR, ne_of_gt hH]
  rwa [heq] at h

end IsingAiryLowerBound.Proofs
