-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.External.GriffithsHurstSherman
public import IsingAiryLowerBound.External.IsingCorrelation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Global GHS Small-Pocket Area Bound (Lemma 6.1, `dec:ghs`)

Uses the proved finite-volume ferromagnetic Ising inequalities (`External.IsingModel`,
`External.IsingCorrelation`, `External.GriffithsHurstSherman`) to establish Paper 261-P Lemma 6.1:
1. **Free-BC pocket magnetization bound via GHS:** on any finite pocket `P` with ferromagnetic
   couplings `J_P` and zero boundary field, `⟨σ_v⟩_{P, free, r} ≤ r * ∑_{w ∈ P} Cov_{P, free, 0}(σ_v, σ_w)`
   for every `r ≥ 0` (by `hasDerivAt_isingMagnetization_line`, `antitoneOn_isingSpinCov_line`,
   and `isingExpect_isingSpinProd_zero_eq_zero_of_odd`).
2. **Exact log-ratio derivative identity and integration:** if `f(r) = log(Z_{Λ\S}(r) / Z_Λ(r))`
   satisfies `f'(r) ≤ -a * |Ŝ_small|` for all `r ∈ [0, h]`, then
   `(Z_{Λ\S}(h) / Z_Λ(h)) / (Z_{Λ\S}(0) / Z_Λ(0)) ≤ exp(-a * h * |Ŝ_small|)`,
   and squaring yields `R(S; h) ≤ exp(-2 a h |Ŝ_small|) ≤ exp(-(M_0 u / (2 R^2)) |Ŝ_small|)`
   (eq. `dec:ghsbd`).
-/

namespace IsingAiryLowerBound.Proofs

open ProbabilityTheory

/-- **Lemma 6.1 (GHS pocket magnetization bound on any finite ferromagnetic Ising graph):**
For any finite vertex set `P`, ferromagnetic coupling matrix `J : Matrix P P ℝ`, inverse
temperature `β ≥ 0`, and uniform field `r ≥ 0`, the free-BC magnetization at `v ∈ P` satisfies
`⟨σ_v⟩_{P, free, r} ≤ β * r * ∑ w : P, Cov_{P, free, 0}(σ_v, σ_w)`. -/
theorem pocket_magnetization_le_ghs {P : Type*} [Fintype P]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix P P ℝ} (hJ : IsFerromagnetic J)
    {r : ℝ} (hr : 0 ≤ r) (v : P) :
    isingExpect β J (fun _ => r) (isingSpinProd {v}) ≤
      β * r * ∑ w : P, isingSpinCov β J 0 {v} {w} := by
  let ones : P → ℝ := fun _ => 1
  let mag : ℝ → ℝ := fun s => isingExpect β J (0 + s • ones) (isingSpinProd {v})
  let C : ℝ := β * ∑ w : P, isingSpinCov β J 0 {v} {w}
  have h0 : mag 0 = 0 := by
    dsimp [mag]
    rw [zero_smul, add_zero]
    exact isingExpect_isingSpinProd_zero_eq_zero_of_odd β J (by simp)
  have hderiv : ∀ s : ℝ,
      HasDerivAt mag (β * ∑ w : P, isingSpinCov β J (0 + s • ones) {v} {w}) s := by
    intro s
    have hd := hasDerivAt_isingMagnetization_line β J 0 ones v s
    simpa [mag, ones] using hd
  have hbound : ∀ s : ℝ, 0 ≤ s →
      β * ∑ w : P, isingSpinCov β J (0 + s • ones) {v} {w} ≤ C := by
    intro s hs
    refine mul_le_mul_of_nonneg_left ?_ hβ
    refine Finset.sum_le_sum fun w _ => ?_
    have hanti := antitoneOn_isingSpinCov_line hβ hJ (h := (0 : P → ℝ)) (v := ones)
      (fun _ => le_rfl) (fun _ => zero_le_one) v w
    have hstep := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa [zero_smul, add_zero] using hstep
  have hderiv_aux : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => mag t - C * t)
        (β * ∑ w : P, isingSpinCov β J (0 + s • ones) {v} {w} - C) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => C * t) C s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul C
    exact (hderiv s).sub hlin
  have hanti_aux : AntitoneOn (fun t : ℝ => mag t - C * t) (Set.Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) ?_ ?_ ?_
    · exact fun s _ => (hderiv_aux s).continuousAt.continuousWithinAt
    · exact fun s _ => (hderiv_aux s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv_aux s).deriv]
      linarith [hbound s (interior_subset hs).1]
  have hineq := hanti_aux ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  simp only [h0, mul_zero, sub_zero] at hineq
  have hmag_r : mag r = isingExpect β J (fun _ => r) (isingSpinProd {v}) := by
    dsimp [mag, ones]
    congr 1; ext w; simp
  rw [hmag_r] at hineq
  dsimp [C] at hineq
  linarith

/-- **Lemma 6.1 (`dec:ghsbd`), exact integration of the small-pocket differential bound:**
If `g(r) = (1/2) log R(S; r)` satisfies `g(0) = 0` and `g'(r) ≤ -a` on `[0, h]` (`h ≥ 0`),
then `R(S; h) = exp(2 * g(h)) ≤ exp(-2 * a * h)`. In particular, with
`a = (1/2) M_0 R^{-1/8} |Ŝ_small|` and `h = u R^{-15/8}`,
`R(S; h) ≤ exp(-M_0 u R^{-2} |Ŝ_small|) ≤ exp(-(M_0 u / (2 R^2)) |Ŝ_small|)`. -/
theorem small_pocket_area_bound_of_deriv
    {g : ℝ → ℝ} {h a : ℝ} (hh : 0 ≤ h) (hg0 : g 0 = 0)
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) h, ∃ g' : ℝ, HasDerivAt g g' r ∧ g' ≤ -a) :
    Real.exp (2 * g h) ≤ Real.exp (-2 * a * h) := by
  have hanti : AntitoneOn (fun r : ℝ => g r + a * r) (Set.Icc 0 h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) ?_ ?_ ?_
    · intro r hr
      rcases hderiv r hr with ⟨g', hg', _⟩
      have hlin : HasDerivAt (fun t : ℝ => a * t) a r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul a
      exact (hg'.add hlin).continuousAt.continuousWithinAt
    · intro r hr
      rcases hderiv r (interior_subset hr) with ⟨g', hg', _⟩
      have hlin : HasDerivAt (fun t : ℝ => a * t) a r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul a
      exact (hg'.add hlin).differentiableAt.differentiableWithinAt
    · intro r hr
      rcases hderiv r (interior_subset hr) with ⟨g', hg', hle⟩
      have hlin : HasDerivAt (fun t : ℝ => a * t) a r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul a
      have hsum : HasDerivAt (fun t : ℝ => g t + a * t) (g' + a) r := hg'.add hlin
      rw [hsum.deriv]
      linarith
  have hineq := hanti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  simp only [hg0, mul_zero, add_zero] at hineq
  exact Real.exp_le_exp.mpr (by linarith)

/-- Exact scaling-exponent cancellation in Lemma 6.1:
`(1/2) M_0 R^{-1/8} * (u R^{-15/8}) * 2 = M_0 u / R^2 ≥ M_0 u / (2 R^2)` for `R > 0`, `M_0, u ≥ 0`. -/
theorem small_pocket_exponent_eq {M0 u R S_card : ℝ} (hR : 0 < R)
    (hM0 : 0 ≤ M0) (hu : 0 ≤ u) (hS : 0 ≤ S_card) :
    Real.exp (-2 * ((1 / 2 : ℝ) * M0 * R ^ (-(1 / 8 : ℝ)) * S_card) * (u * R ^ (-(15 / 8 : ℝ)))) ≤
      Real.exp (-(M0 * u / (2 * R ^ 2)) * S_card) := by
  apply Real.exp_le_exp.mpr
  have hRpow : R ^ (-(1 / 8 : ℝ)) * R ^ (-(15 / 8 : ℝ)) = (R ^ 2)⁻¹ := by
    rw [← Real.rpow_add hR]
    rw [show -(1 / 8 : ℝ) + -(15 / 8 : ℝ) = -(2 : ℝ) by norm_num]
    rw [Real.rpow_neg hR.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have heq : -2 * ((1 / 2 : ℝ) * M0 * R ^ (-(1 / 8 : ℝ)) * S_card) * (u * R ^ (-(15 / 8 : ℝ))) =
      -(M0 * u / R ^ 2) * S_card := by
    calc -2 * ((1 / 2 : ℝ) * M0 * R ^ (-(1 / 8 : ℝ)) * S_card) * (u * R ^ (-(15 / 8 : ℝ)))
        = -(M0 * u * (R ^ (-(1 / 8 : ℝ)) * R ^ (-(15 / 8 : ℝ)))) * S_card := by ring
      _ = -(M0 * u * (R ^ 2)⁻¹) * S_card := by rw [hRpow]
      _ = -(M0 * u / R ^ 2) * S_card := by rw [div_eq_mul_inv]
  rw [heq]
  have hnn : 0 ≤ M0 * u / (2 * R ^ 2) * S_card := by positivity
  have h2 : M0 * u / R ^ 2 = 2 * (M0 * u / (2 * R ^ 2)) := by
    field_simp [hR.ne']
  rw [h2]
  nlinarith

end IsingAiryLowerBound.Proofs
