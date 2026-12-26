-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import IsingAiryLowerBound.Proofs.RobinLaplacian
public import IsingAiryLowerBound.Proofs.FreeFermionSpectrum

@[expose] public section

/-!
# Exact Discrete Robin Laplacian Eigenmodes and Quantization (Lemma 2.2(ii))

Completes the finite-`N` spectral theory of the Robin Laplacian `L_N = robinLaplacian N (1 - ρ₀) (1 - ρ_N)`
from Paper 261-P Lemma 2.2(ii) without any assumed range or eigenvector hypothesis:

1. **Exact eigenvector equation (`robinLaplacian_mulVec_sin`):**
   Whenever `k ∈ (0, π)` and `θ₀` satisfy the boundary conditions
   `sin k * cos θ₀ = (cos k - ρ₀) * sin θ₀` and
   `sin k * cos (k * N + θ₀) = -(cos k - ρ_N) * sin (k * N + θ₀)`,
   the sequence `v j = c * sin (k * j + θ₀)` is an exact eigenvector of
   `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalue `2 * sin (k / 2) ^ 2`.
2. **Exact phase function `robinPhase ρ k` and quantization (`robin_quantization_and_eigenvector_bounds`):**
   For `0 < ρ < 1`, `robinPhase ρ k = π / 2 - arctan ((cos k - ρ) / sin k)` on `(0, π)`
   (extended continuously by `0` at `0` and `π` at `π`) satisfies
   `HasDerivAt (robinPhase ρ) ((1 - ρ cos k) / (1 - 2 ρ cos k + ρ²)) k` and the exact
   boundary identity `sin k * cos (robinPhase ρ k) = (cos k - ρ) * sin (robinPhase ρ k)`.
   Hence `Φ(k) = k * N + robinPhase ρ₀ k + robinPhase ρ_N k` maps `[0, π]` strictly increasingly
   onto `[0, (N + 2) π]`, giving for each `m ∈ {1, ..., N + 1}` a root `k_m ∈ (0, π)` of
   `Φ(k_m) = m π` whose normalized sine mode `v_m` is an exact eigenvector of
   `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` obeying the proved spacing and uniform `L^∞` /
   first-difference bounds whenever `1 / (1 - ρ₀) + 1 / (1 - ρ_N) ≤ N`.
-/

namespace IsingAiryLowerBound.Proofs

open scoped Real

/-- Continuous Robin boundary phase function `θ_ρ(k)` on `[0, π]`:
`θ_ρ(0) = 0`, `θ_ρ(π) = π`, and `θ_ρ(k) = π / 2 - arctan ((cos k - ρ) / sin k)` for `k ∈ (0, π)`. -/
noncomputable def robinPhase (ρ k : ℝ) : ℝ :=
  if k ≤ 0 then 0
  else if Real.pi ≤ k then Real.pi
  else Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k)

theorem robinPhase_eq_of_Ioo {ρ k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    robinPhase ρ k = Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k) := by
  unfold robinPhase
  rw [if_neg (not_le.mpr hk0), if_neg (not_le.mpr hkpi)]

theorem robinPhase_zero (ρ : ℝ) : robinPhase ρ 0 = 0 := by
  unfold robinPhase; simp

theorem robinPhase_pi (ρ : ℝ) : robinPhase ρ Real.pi = Real.pi := by
  unfold robinPhase
  rw [if_neg (not_le.mpr Real.pi_pos), if_pos le_rfl]

/-- Exact boundary trigonometric identity for `robinPhase ρ k`:
`sin k * cos (robinPhase ρ k) = (cos k - ρ) * sin (robinPhase ρ k)` for all `k ∈ (0, π)`. -/
theorem sin_mul_cos_robinPhase {ρ k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    Real.sin k * Real.cos (robinPhase ρ k) = (Real.cos k - ρ) * Real.sin (robinPhase ρ k) := by
  rw [robinPhase_eq_of_Ioo hk0 hkpi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  set t : ℝ := (Real.cos k - ρ) / Real.sin k
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  have hcos_pos : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
  have htan : Real.sin (Real.arctan t) / Real.cos (Real.arctan t) = t := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsin_eq : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) :=
    (div_eq_iff (ne_of_gt hcos_pos)).mp htan
  rw [hsin_eq]
  dsimp only [t]
  field_simp [ne_of_gt hsin_pos]

/-- Exact derivative of `robinPhase ρ` on `(0, π)`:
`(robinPhase ρ)'(k) = (1 - ρ cos k) / (1 - 2 ρ cos k + ρ²)`. -/
theorem hasDerivAt_robinPhase {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hk0 : 0 < k) (hkpi : k < Real.pi) :
    HasDerivAt (robinPhase ρ)
      ((1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2)) k := by
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  have hsin_ne : Real.sin k ≠ 0 := ne_of_gt hsin_pos
  have hev : robinPhase ρ =ᶠ[nhds k]
      fun x => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x) := by
    have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨hk0, hkpi⟩] with x hx
    exact robinPhase_eq_of_Ioo hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun x => Real.cos x - ρ) (-Real.sin k) k :=
    (Real.hasDerivAt_cos k).sub_const ρ
  have hquot : HasDerivAt (fun x => (Real.cos x - ρ) / Real.sin x)
      (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2) k :=
    hnum.div (Real.hasDerivAt_sin k) hsin_ne
  have harc : HasDerivAt (fun x => Real.arctan ((Real.cos x - ρ) / Real.sin x))
      ((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2)) k := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan ((Real.cos k - ρ) / Real.sin k)).comp k hquot
  have hsub : HasDerivAt (fun x => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
      (-((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2))) k := by
    simpa using (hasDerivAt_const k (Real.pi / 2)).fun_sub harc
  have hcs : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  have hden_pos : 0 < 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by
    have hcos_le : Real.cos k ≤ 1 := Real.cos_le_one k
    have : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by nlinarith
    have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have h1p : 1 + ((Real.cos k - ρ) / Real.sin k) ^ 2 =
      (1 - 2 * ρ * Real.cos k + ρ ^ 2) / Real.sin k ^ 2 := by
    field_simp [hsin_ne]
    nlinarith [hcs]
  have hval : -((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2)) =
      (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) := by
    rw [h1p]
    field_simp [hsin_ne, ne_of_gt hden_pos]
    nlinarith [hcs]
  rwa [hval] at hsub

/-- Continuity of `robinPhase ρ` on `[0, π]` for `0 < ρ < 1`. -/
theorem continuousOn_robinPhase {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContinuousOn (robinPhase ρ) (Set.Icc 0 Real.pi) := by
  intro k hk
  rcases eq_or_lt_of_le hk.1 with rfl | hk0
  · -- Right limit at `k = 0`: `(cos k - ρ) / sin k → +∞` so `π/2 - arctan(...) → 0`
    rw [ContinuousWithinAt, robinPhase_zero]
    have hpos_num : 0 < 1 - ρ := by linarith
    have hquot : Filter.Tendsto (fun x : ℝ => (Real.cos x - ρ) / Real.sin x)
        (nhdsWithin 0 (Set.Ioo 0 Real.pi)) Filter.atTop := by
      have hnum : Filter.Tendsto (fun x : ℝ => Real.cos x - ρ)
          (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds (1 - ρ)) := by
        simpa using ((Real.continuous_cos.tendsto 0).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
      have hden : Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      exact Filter.Tendsto.pos_mul_atTop hpos_num hnum (tendsto_inv_nhdsGT_zero.comp hden)
    have harc : Filter.Tendsto (fun x : ℝ => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
        (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds 0) := by
      have ht := Real.tendsto_arctan_atTop.comp hquot
      have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub (ht.mono_right nhdsWithin_le_nhds)
      simpa using hsub
    have hioo : Filter.Tendsto (robinPhase ρ) (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds 0) := by
      refine harc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (robinPhase_eq_of_Ioo hx.1 hx.2).symm
    -- Combine `{0}` with `Ioo 0 π`
    rw [Metric.tendsto_nhdsWithin_nhds] at hioo ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hioo ε hε
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x hx hdist => ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa [robinPhase_zero] using hε
    · have hxpi : x < Real.pi := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hdist' : dist x 0 < δ := lt_of_lt_of_le hdist (min_le_left _ _)
      exact hball ⟨hx0, hxpi⟩ hdist'
  · rcases eq_or_lt_of_le hk.2 with rfl | hkpi
    · -- Left limit at `k = π`: `(cos k - ρ) / sin k → -∞` so `π/2 - arctan(...) → π`
      rw [ContinuousWithinAt, robinPhase_pi]
      have hneg_num : -1 - ρ < 0 := by linarith
      have hquot : Filter.Tendsto (fun x : ℝ => (Real.cos x - ρ) / Real.sin x)
          (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) Filter.atBot := by
        have hnum : Filter.Tendsto (fun x : ℝ => Real.cos x - ρ)
            (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds (-1 - ρ)) := by
          simpa using ((Real.continuous_cos.tendsto Real.pi).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        have hden : Filter.Tendsto Real.sin (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
        exact Filter.Tendsto.neg_mul_atTop hneg_num hnum (tendsto_inv_nhdsGT_zero.comp hden)
      have harc : Filter.Tendsto (fun x : ℝ => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
          (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds Real.pi) := by
        have ht := Real.tendsto_arctan_atBot.comp hquot
        have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub (ht.mono_right nhdsWithin_le_nhds)
        simpa [sub_neg_eq_add, add_halves] using hsub
      have hioo : Filter.Tendsto (robinPhase ρ) (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds Real.pi) := by
        refine harc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (robinPhase_eq_of_Ioo hx.1 hx.2).symm
      rw [Metric.tendsto_nhdsWithin_nhds] at hioo ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hioo ε hε
      refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x hx hdist => ?_⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hxpi
      · simpa [robinPhase_pi] using hε
      · have hx0 : 0 < x := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxpi)] at hdist
          have : Real.pi - x < Real.pi := lt_of_lt_of_le (by linarith) (min_le_right _ _)
          linarith
        have hdist' : dist x Real.pi < δ := lt_of_lt_of_le hdist (min_le_left _ _)
        exact hball ⟨hx0, hxpi⟩ hdist'
    · exact (hasDerivAt_robinPhase hρ0 hρ1 hk0 hkpi).continuousAt.continuousWithinAt

/-- **Exact discrete Robin Laplacian eigenvector equation (Lemma 2.2(ii)):**
If `N ≥ 1`, `k ∈ (0, π)`, and `θ₀` satisfies the left and right Robin boundary conditions
`sin k * cos θ₀ = (cos k - ρ₀) * sin θ₀` and
`sin k * cos (k * N + θ₀) = -(cos k - ρ_N) * sin (k * N + θ₀)`,
then `v j := c * sin (k * j + θ₀)` satisfies the exact eigenvalue equation
`(robinLaplacian N (1 - ρ₀) (1 - ρ_N)).mulVec v = (2 * sin (k / 2) ^ 2) • v`. -/
theorem robinLaplacian_mulVec_sin {N : ℕ} (hN : 1 ≤ N) {ρ0 ρN k θ0 c : ℝ}
    (hL0 : Real.sin k * Real.cos θ0 = (Real.cos k - ρ0) * Real.sin θ0)
    (hLN : Real.sin k * Real.cos (k * (N : ℝ) + θ0) =
      -(Real.cos k - ρN) * Real.sin (k * (N : ℝ) + θ0)) :
    let v : Fin (N + 1) → ℝ := fun j => c * Real.sin (k * (j.val : ℝ) + θ0)
    (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec v = (2 * Real.sin (k / 2) ^ 2) • v := by
  intro v
  have h2sin : 2 * Real.sin (k / 2) ^ 2 = 1 - Real.cos k := by
    have hc := Real.cos_two_mul (k / 2)
    have hs := Real.sin_sq_add_cos_sq (k / 2)
    have h2 : 2 * (k / 2) = k := by ring
    rw [h2] at hc
    linarith
  ext i
  rw [Pi.smul_apply, smul_eq_mul, h2sin, Matrix.mulVec, dotProduct]
  -- Evaluate the tridiagonal sum `∑ j, robinLaplacian i j * v j` cleanly by cases on `i`
  have hrow_of_ne : ∀ j : Fin (N + 1), j ≠ i →
      robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
      (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) +
      (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) := by
    intro j hji
    have hij : i ≠ j := Ne.symm hji
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hL_def : robinLaplacian N (1 - ρ0) (1 - ρN) i j =
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℝ) else 0 := by
      unfold robinLaplacian
      rw [Matrix.of_apply, if_neg hij]
    rw [hL_def]
    by_cases hup : i.val + 1 = j.val
    · have hiN : i.val < N := by omega
      have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hup.symm
      rw [if_pos (Or.inl hup), dif_pos hiN, if_pos hj_eq]
      by_cases h0 : 0 < i.val
      · have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        rw [dif_pos h0, if_neg hne, hj_eq, add_zero]
      · rw [dif_neg h0, hj_eq, add_zero]
    · by_cases hdn : j.val + 1 = i.val
      · have h0 : 0 < i.val := by omega
        have hlt_m : i.val - 1 < N + 1 := by omega
        have hj_eq : j = ⟨i.val - 1, hlt_m⟩ := Fin.ext (by dsimp only; omega)
        rw [if_pos (Or.inr hdn), dif_pos h0, if_pos hj_eq]
        by_cases hiN : i.val < N
        · have hne : j ≠ ⟨i.val + 1, by omega⟩ := fun he => by
            have := congrArg Fin.val he; simp at this; omega
          rw [dif_pos hiN, if_neg hne, hj_eq, zero_add]
        · rw [dif_neg hiN, hj_eq, zero_add]
      · rw [if_neg (by tauto), zero_mul]
        have h1 : (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; exact hup (congrArg Fin.val hb).symm
          · rfl
          · rfl
        have h2 : (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this; omega
          · rfl
          · rfl
        rw [h1, h2, add_zero]
  have hrow : ∑ j : Fin (N + 1), robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
      robinLaplacian N (1 - ρ0) (1 - ρN) i i * v i +
      (if h : i.val < N then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0) +
      (if h : 0 < i.val then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0) := by
    have hsplit : ∀ j : Fin (N + 1),
        robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
        (if j = i then robinLaplacian N (1 - ρ0) (1 - ρN) i i * v i else 0) +
        (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) +
        (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have h1 : (if h : j.val < N then if j = ⟨j.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨j.val + 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this
          · rfl
          · rfl
        have h2 : (if h : 0 < j.val then if j = ⟨j.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨j.val - 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this; omega
          · rfl
          · rfl
        rw [if_pos rfl, h1, h2, add_zero, add_zero]
      · rw [if_neg hji, zero_add]
        exact hrow_of_ne j hji
    rw [Finset.sum_congr rfl fun j _ => hsplit j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hs1 : (∑ j : Fin (N + 1),
        if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) =
        if h : i.val < N then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 := by
      by_cases hiN : i.val < N
      · simp only [dif_pos hiN, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [dif_neg hiN, Finset.sum_const_zero]
    have hs2 : (∑ j : Fin (N + 1),
        if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) =
        if h : 0 < i.val then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 := by
      by_cases h0 : 0 < i.val
      · simp only [dif_pos h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [dif_neg h0, Finset.sum_const_zero]
    rw [hs1, hs2]
  rw [hrow]
  by_cases hi0 : i.val = 0
  · -- Left boundary `i = 0`
    have hiN : i.val < N := by omega
    have hi_ne_N : i.val ≠ N := by omega
    have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 - ρ0 / 2 := by
      unfold robinLaplacian
      rw [Matrix.of_apply, if_pos rfl, if_pos hiN, if_neg (by omega : ¬(0 < i.val)),
        if_pos hi0, if_neg hi_ne_N]
      ring
    rw [hdiag, dif_pos hiN, dif_neg (by omega : ¬(0 < i.val)), add_zero]
    dsimp only [v]
    simp only [hi0, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
    rw [Real.sin_add]
    have hmul := congrArg (c * ·) hL0
    linarith [hmul]
  · by_cases hiN : i.val = N
    · -- Right boundary `i = N`
      have h0i : 0 < i.val := by omega
      have hnotN : ¬(i.val < N) := by omega
      have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 - ρN / 2 := by
        unfold robinLaplacian
        rw [Matrix.of_apply, if_pos rfl, if_neg hnotN, if_pos h0i,
          if_neg hi0, if_pos hiN]
        ring
      rw [hdiag, dif_neg hnotN, add_zero, dif_pos h0i]
      dsimp only [v]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : N - 1 + 1 = N := by omega
        have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
        linarith
      simp only [hiN, hcast]
      have harg : k * ((N : ℝ) - 1) + θ0 = (k * (N : ℝ) + θ0) - k := by ring
      rw [harg, Real.sin_sub]
      have hmul := congrArg (c * ·) hLN
      linarith [hmul]
    · -- Interior `0 < i < N`
      have h0i : 0 < i.val := by omega
      have hiN' : i.val < N := by omega
      have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 := by
        unfold robinLaplacian
        rw [Matrix.of_apply, if_pos rfl, if_pos hiN', if_pos h0i,
          if_neg hi0, if_neg hiN]
        ring
      rw [hdiag, dif_pos hiN', dif_pos h0i]
      dsimp only [v]
      have hcast_p : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
      have hcast_m : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
        have : i.val - 1 + 1 = i.val := by omega
        have h1 : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by exact_mod_cast this
        linarith
      have h1 : Real.sin (k * ((i.val + 1 : ℕ) : ℝ) + θ0) =
          Real.sin ((k * (i.val : ℝ) + θ0) + k) := by
        congr 1; rw [hcast_p]; ring
      have h2 : Real.sin (k * ((i.val - 1 : ℕ) : ℝ) + θ0) =
          Real.sin ((k * (i.val : ℝ) + θ0) - k) := by
        congr 1; rw [hcast_m]; ring
      rw [h1, h2, Real.sin_add (k * (i.val : ℝ) + θ0) k, Real.sin_sub (k * (i.val : ℝ) + θ0) k]
      ring

/-- **Full Robin quantization, spacing, and eigenvector bounds (Lemma 2.2(ii)):**
For `N ≥ 3`, `0 < ρ_N < ρ_0 < 1` with `1 / (1 - ρ_0) + 1 / (1 - ρ_N) ≤ N`, `4 ≤ W * R`,
and `|N - 2 W R| ≤ 1`:
there exist strictly increasing quantized momenta `k : ℕ → ℝ` (`1 ≤ m ≤ N + 1`) solving
`k m * N + robinPhase ρ0 (k m) + robinPhase ρN (k m) = m * π` such that:
1. `(m : ℝ) * π / (2 N) ≤ k m ≤ π - π / (2 N)` and `k (m + 1) - k m ≥ π / (2 N)` (proved, not assumed!);
2. For each `m ∈ {1, ..., N + 1}`, there exists a unit-norm vector `v : Fin (N + 1) → ℝ`
   (`∑ j, (v j)^2 = 1`) which is an **exact eigenvector** of `robinLaplacian N (1 - ρ0) (1 - ρN)`
   with eigenvalue `2 * sin (k m / 2) ^ 2` and satisfies `|v j| ≤ 2 / √(W R)` and
   `|v j - v (j - 1)| ≤ 2 * k m / √(W R)`. -/
theorem robin_quantization_and_eigenvector_bounds {N : ℕ} {ρ0 ρN W R : ℝ}
    (hN : 3 ≤ N) (hρN : 0 < ρN) (hρ : ρN < ρ0) (hρ0 : ρ0 < 1)
    (hN_large : 1 / (1 - ρ0) + 1 / (1 - ρN) ≤ (N : ℝ))
    (hWR : 4 ≤ W * R) (hN_approx : |(N : ℝ) - 2 * W * R| ≤ 1) :
    let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
    ∃ k : ℕ → ℝ,
      (∀ m, 1 ≤ m → m ≤ N + 1 →
        0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi ∧
        (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m ∧
        k m ≤ Real.pi - Real.pi / (2 * (N : ℝ))) ∧
      (∀ m, 1 ≤ m → m ≤ N → Real.pi / (2 * (N : ℝ)) ≤ k (m + 1) - k m) ∧
      (∀ m, 1 ≤ m → m ≤ N + 1 →
        ∃ v : Fin (N + 1) → ℝ,
          (∑ j : Fin (N + 1), v j ^ 2 = 1) ∧
          (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec v =
            (2 * Real.sin (k m / 2) ^ 2) • v ∧
          (∀ j : Fin (N + 1), |v j| ≤ 2 / Real.sqrt (W * R)) ∧
          (∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val),
            |v j - v ⟨j.val - 1, by omega⟩| ≤ 2 * k m / Real.sqrt (W * R))) := by
  intro Φ
  have hρ0_pos : 0 < ρ0 := lt_trans hρN hρ
  have hρN_lt1 : ρN < 1 := lt_trans hρ hρ0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    ((continuous_id.mul continuous_const).continuousOn.add
      (continuousOn_robinPhase hρ0_pos hρ0)).add (continuousOn_robinPhase hρN hρN_lt1)
  let Φ' : ℝ → ℝ := fun k =>
    (N : ℝ) +
    (1 - ρ0 * Real.cos k) / (1 - 2 * ρ0 * Real.cos k + ρ0 ^ 2) +
    (1 - ρN * Real.cos k) / (1 - 2 * ρN * Real.cos k + ρN ^ 2)
  have hΦ_deriv : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt Φ (Φ' k) k := fun k hk => by
    have h1 : HasDerivAt (fun x => x * (N : ℝ)) (N : ℝ) k := by
      simpa [one_mul] using (hasDerivAt_id k).mul_const (N : ℝ)
    exact (h1.add (hasDerivAt_robinPhase hρ0_pos hρ0 hk.1 hk.2)).add
      (hasDerivAt_robinPhase hρN hρN_lt1 hk.1 hk.2)
  have hΦ'_pos : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Φ' k := fun k _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0 (k := k)).1
    have bN := (robin_phase_deriv_bounds hρN hρN_lt1 (k := k)).1
    dsimp only [Φ']; linarith
  have hΦ'_le : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, Φ' k ≤ 2 * (N : ℝ) := fun k _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0 (k := k)).2
    have bN := (robin_phase_deriv_bounds hρN hρN_lt1 (k := k)).2
    dsimp only [Φ']; linarith
  have hΦ_strict : StrictMonoOn Φ (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hΦ_cont fun x hx => by
      rw [interior_Icc] at hx
      rw [(hΦ_deriv x hx).deriv]
      exact hΦ'_pos x hx
  have hΦ0 : Φ 0 = 0 := by simp [Φ, robinPhase_zero]
  have hΦpi : Φ Real.pi = ((N + 2 : ℕ) : ℝ) * Real.pi := by
    simp [Φ, robinPhase_pi]; push_cast; ring
  have hslope : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      Φ b - Φ a ≤ 2 * (N : ℝ) * (b - a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont_ab : ContinuousOn Φ (Set.Icc a b) :=
        hΦ_cont.mono (Set.Icc_subset_Icc ha hb)
      have hdiff_ab : DifferentiableOn ℝ Φ (Set.Ioo a b) := fun x hx =>
        (hΦ_deriv x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope Φ hlt hcont_ab hdiff_ab
      have hcd : deriv Φ c = Φ' c :=
        (hΦ_deriv c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩).deriv
      have hle : Φ' c ≤ 2 * (N : ℝ) := hΦ'_le c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
      rw [hcd] at hmc
      have hdiv : (Φ b - Φ a) / (b - a) ≤ 2 * (N : ℝ) := by linarith
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv
  have hex : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
      ∃ km ∈ Set.Ioo (0 : ℝ) Real.pi, Φ km = (m : ℝ) * Real.pi := by
    intro m hm1 hm2
    have hmem : (m : ℝ) * Real.pi ∈ Set.Icc (Φ 0) (Φ Real.pi) := by
      rw [hΦ0, hΦpi]
      refine ⟨mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le,
        mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le⟩
      exact_mod_cast (show m ≤ N + 2 by omega)
    obtain ⟨km, hkm_cc, hkm_eq⟩ := intermediate_value_Icc Real.pi_pos.le hΦ_cont hmem
    have hkm0 : 0 < km := by
      rcases eq_or_lt_of_le hkm_cc.1 with rfl | hpos
      · exfalso; rw [hΦ0] at hkm_eq
        have : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
        linarith
      · exact hpos
    have hkmpi : km < Real.pi := by
      rcases eq_or_lt_of_le hkm_cc.2 with rfl | hlt
      · exfalso; rw [hΦpi] at hkm_eq
        have hltm : ((m : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m < N + 2 by omega)
        have : (m : ℝ) * Real.pi < ((N + 2 : ℕ) : ℝ) * Real.pi :=
          mul_lt_mul_of_pos_right hltm Real.pi_pos
        linarith
      · exact hlt
    exact ⟨km, ⟨hkm0, hkmpi⟩, hkm_eq⟩
  classical
  let k : ℕ → ℝ := fun m =>
    if h : 1 ≤ m ∧ m ≤ N + 1 then (hex m h.1 h.2).choose else 0
  have hk_spec : ∀ m, 1 ≤ m → m ≤ N + 1 →
      0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi := by
    intro m hm1 hm2
    dsimp only [k]
    rw [dif_pos ⟨hm1, hm2⟩]
    have hs := (hex m hm1 hm2).choose_spec
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  have hk_mono : ∀ m, 1 ≤ m → m ≤ N → k m < k (m + 1) := by
    intro m hm1 hmN
    obtain ⟨h1a, h1b, h1e⟩ := hk_spec m hm1 (by omega)
    obtain ⟨h2a, h2b, h2e⟩ := hk_spec (m + 1) (by omega) (by omega)
    by_contra hle
    push Not at hle
    have hΦle := hΦ_strict.monotoneOn ⟨h2a.le, h2b.le⟩ ⟨h1a.le, h1b.le⟩ hle
    rw [h1e, h2e] at hΦle
    push_cast at hΦle
    linarith [Real.pi_pos]
  refine ⟨k, ?_, ?_, ?_⟩
  · intro m hm1 hm2
    obtain ⟨h0, hpi, heq⟩ := hk_spec m hm1 hm2
    have hlow : (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m := by
      have hs := hslope 0 (k m) le_rfl h0.le hpi.le
      rw [hΦ0, heq, sub_zero, sub_zero] at hs
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhigh : Real.pi / (2 * (N : ℝ)) ≤ Real.pi - k m := by
      have hs := hslope (k m) Real.pi h0.le hpi.le le_rfl
      rw [hΦpi, heq] at hs
      have hdiff : Real.pi ≤ ((N + 2 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi := by
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ N + 2 by omega)
        have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm1_eq] at hle
        nlinarith [Real.pi_pos]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨h0, hpi, heq, hlow, by linarith⟩
  · intro m hm1 hmN
    obtain ⟨h1a, h1b, h1e⟩ := hk_spec m hm1 (by omega)
    obtain ⟨h2a, h2b, h2e⟩ := hk_spec (m + 1) (by omega) (by omega)
    have hlt := hk_mono m hm1 hmN
    have hs := hslope (k m) (k (m + 1)) h1a.le hlt.le h2b.le
    rw [h1e, h2e] at hs
    have hpi_eq : ((m + 1 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi = Real.pi := by
      push_cast; ring
    rw [hpi_eq] at hs
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro m hm1 hm2
    obtain ⟨h0, hpi, heq⟩ := hk_spec m hm1 hm2
    have hlow : Real.pi / (2 * (N : ℝ)) ≤ k m := by
      have hs := hslope 0 (k m) le_rfl h0.le hpi.le
      rw [hΦ0, heq, sub_zero, sub_zero] at hs
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : Real.pi ≤ (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhigh : k m ≤ Real.pi - Real.pi / (2 * (N : ℝ)) := by
      have hs := hslope (k m) Real.pi h0.le hpi.le le_rfl
      rw [hΦpi, heq] at hs
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ N + 2 by omega)
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1_eq] at hle
      have hdiff : Real.pi ≤ ((N + 2 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi := by
        nlinarith [Real.pi_pos]
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi - k m :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    set θ0 : ℝ := robinPhase ρ0 (k m)
    set θN : ℝ := robinPhase ρN (k m)
    set S : ℝ := ∑ j ∈ Finset.range (N + 1), Real.sin (k m * (j : ℝ) + θ0) ^ 2
    -- Prove `S > 0` via `lagrange_sin_sq_sum` and `sin_ge_three_div_two_N`
    have hsin_ge : 3 / (2 * (N : ℝ)) ≤ Real.sin (k m) :=
      sin_ge_three_div_two_N hN hlow hhigh
    have hsin_pos : 0 < Real.sin (k m) := lt_of_lt_of_le (by positivity) hsin_ge
    have hS_pos : 0 < S := by
      have hlag := lagrange_sin_sq_sum N (k m) θ0 (ne_of_gt hsin_pos)
      have hcos_le : |Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)| ≤ 1 := by
        rw [abs_mul]
        calc |Real.sin (((N + 1 : ℝ)) * k m)| * |Real.cos ((N : ℝ) * k m + 2 * θ0)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdiv_le : (Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)) /
          (2 * Real.sin (k m)) ≤ (N : ℝ) / 3 := by
        have h1 : Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0) ≤ 1 :=
          (le_abs_self _).trans hcos_le
        have h2eq : 2 * (3 / (2 * (N : ℝ))) = 3 / (N : ℝ) := by
          field_simp [ne_of_gt hNpos]
        have h2 : 3 / (N : ℝ) ≤ 2 * Real.sin (k m) := by linarith
        calc (Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)) / (2 * Real.sin (k m))
            ≤ 1 / (2 * Real.sin (k m)) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / (3 / (N : ℝ)) := one_div_le_one_div_of_le (by positivity) h2
          _ = (N : ℝ) / 3 := by field_simp [ne_of_gt hNpos]
      dsimp only [S]; linarith
    let c : ℝ := 1 / Real.sqrt S
    have hc_norm : c ^ 2 * S = 1 := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hS_pos.le, one_div_mul_cancel (ne_of_gt hS_pos)]
    let v : Fin (N + 1) → ℝ := fun j => c * Real.sin (k m * (j.val : ℝ) + θ0)
    have hv_norm : ∑ j : Fin (N + 1), v j ^ 2 = 1 := by
      dsimp only [v]
      have hsum_eq : ∑ j : Fin (N + 1), (c * Real.sin (k m * (j.val : ℝ) + θ0)) ^ 2 =
          c ^ 2 * ∑ j : Fin (N + 1), Real.sin (k m * (j.val : ℝ) + θ0) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sin (k m * (j : ℝ) + θ0) ^ 2)]
      exact hc_norm
    have hL0 : Real.sin (k m) * Real.cos θ0 = (Real.cos (k m) - ρ0) * Real.sin θ0 :=
      sin_mul_cos_robinPhase h0 hpi
    have hLN : Real.sin (k m) * Real.cos (k m * (N : ℝ) + θ0) =
        -(Real.cos (k m) - ρN) * Real.sin (k m * (N : ℝ) + θ0) := by
      have hangle : k m * (N : ℝ) + θ0 = (m : ℝ) * Real.pi - θN := by
        dsimp only [Φ] at heq; linarith
      rw [hangle, Real.cos_sub, Real.sin_sub]
      have hsin_mpi : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
      have hcos_mpi : Real.cos ((m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := Real.cos_nat_mul_pi m
      rw [hsin_mpi, hcos_mpi]
      have hθN := sin_mul_cos_robinPhase (ρ := ρN) h0 hpi
      have h1 : Real.sin (k m) * ((-1 : ℝ) ^ m * Real.cos θN + 0 * Real.sin θN) =
          (-1 : ℝ) ^ m * (Real.sin (k m) * Real.cos θN) := by ring
      have h2 : -(Real.cos (k m) - ρN) * (0 * Real.cos θN - (-1 : ℝ) ^ m * Real.sin θN) =
          (-1 : ℝ) ^ m * ((Real.cos (k m) - ρN) * Real.sin θN) := by ring
      rw [h1, h2, hθN]
    have heig := robinLaplacian_mulVec_sin (by omega : 1 ≤ N) (c := c) hL0 hLN
    have hbd := uniform_eigenvector_bounds hN hWR hN_approx hlow hhigh hc_norm
    refine ⟨v, hv_norm, heig, fun j => hbd.2.1 j.val, fun j hj => ?_⟩
    have hdiff := hbd.2.2 j.val hj
    rw [abs_of_pos h0] at hdiff
    exact hdiff

end IsingAiryLowerBound.Proofs
