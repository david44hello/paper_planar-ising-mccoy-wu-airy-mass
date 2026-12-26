-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Defs.Core
public import IsingAiryLowerBound.Proofs.AiryProperties
public import IsingAiryLowerBound.Proofs.StripAndLowEnergy

@[expose] public section

/-!
# Non-Vacuity Witness for `PublishedScalingInputs`

Constructs an explicit concrete model satisfying every field of `NarrowStripBridge`,
`DualDecayBridge`, `WallPinningBridge`, `ZigzagTubeBridge`, `DecompositionBridge`, and
`PublishedScalingInputs` simultaneously, proving that the external and interface hypotheses
of Paper 261-P are logically consistent and non-vacuous.
-/

namespace IsingAiryLowerBound

open Filter Topology
open scoped Real

/-- Concrete non-vacuous instance of `NarrowStripBridge` with exact Airy gap
`mGap u W R = mu + lambda1 * u ^ (2 / 3 : ℝ)`. -/
noncomputable def witnessNarrowStrip : NarrowStripBridge where
  mGap := fun u _ _ => mu + lambda1 * u ^ (2 / 3 : ℝ)
  C_err := 0
  C_err_nonneg := le_rfl
  ims_spectral_reduction := by
    intro δ hδ
    refine ⟨1, zero_lt_one, fun u hu0 _ W _ _ => ?_⟩
    have hmu : 0 < mu := by unfold mu kappa; norm_num
    have hlam : 0 < lambda1 := by
      unfold lambda1 M0 kappa
      have hz := Proofs.airyFirstZero_pos
      positivity
    set g : ℝ := mu + lambda1 * u ^ (2 / 3 : ℝ)
    have hg_pos : 0 < g := by
      have : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
      positivity
    filter_upwards [eventually_gt_atTop (max 1 (2 * g ^ 2 / (δ * u ^ (2 / 3 : ℝ)) + 2 * g))] with R hR
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hRpos : 0 < R := by linarith
    have hRbig : 2 * g ^ 2 / (δ * u ^ (2 / 3 : ℝ)) + 2 * g < R :=
      lt_of_le_of_lt (le_max_right _ _) hR
    refine ⟨hRpos, 1, Real.exp (-(g / R)), le_rfl, Real.exp_pos _, ?_, ?_⟩
    · rw [div_one, Real.log_exp]
      field_simp [ne_of_gt hRpos]
    · have hexp : Real.exp (-(g / R)) ≤ 1 - g / R + (g / R) ^ 2 / 2 :=
        Proofs.exp_neg_le_one_sub_add_sq (div_nonneg hg_pos.le hRpos.le)
      have hquad : (g / R) ^ 2 / 2 ≤ δ * u ^ (2 / 3 : ℝ) / R := by
        have hδu : 0 < δ * u ^ (2 / 3 : ℝ) := mul_pos hδ (Real.rpow_pos_of_pos hu0 _)
        have h1 : g ^ 2 / 2 ≤ δ * u ^ (2 / 3 : ℝ) * R := by
          have hRge : 2 * g ^ 2 / (δ * u ^ (2 / 3 : ℝ)) < R := by linarith
          have hmul : 2 * g ^ 2 < R * (δ * u ^ (2 / 3 : ℝ)) := (div_lt_iff₀ hδu).mp hRge
          nlinarith
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hRpos]
        nlinarith
      simp only [zero_mul, sub_zero]
      have hrhs : 1 - (1 / R) * (mu + (lambda1 - δ) * u ^ (2 / 3 : ℝ)) =
          1 - g / R + δ * u ^ (2 / 3 : ℝ) / R := by
        dsimp only [g]
        ring
      rw [hrhs]
      linarith

/-- Concrete non-vacuous instance of `DualDecayBridge` (`pDRC = pFK = 0`). -/
noncomputable def witnessDualDecay : DualDecayBridge where
  pDRC := fun _ _ => 0
  pFK := fun _ _ => 0
  R0 := 1
  hR0 := le_rfl
  p_long := 1
  hp_long := zero_lt_one
  c3 := 1
  hc3 := zero_lt_one
  C2 := 1
  hC2 := zero_le_one
  drc_inputs := fun R _ hR _ =>
    ⟨0, 1, R ^ (-(1 / 8 : ℝ)), le_rfl, by norm_num, by norm_num,
      Real.rpow_nonneg (by linarith) _,
      by
        have hRpos : 0 < R := by linarith
        rw [← Real.rpow_natCast (R ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul hRpos.le]
        have hpos : 0 < R ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hRpos _
        have heq : (-(1 / 8 : ℝ)) * (2 : ℕ) = (-1 / 4 : ℝ) := by norm_num
        rw [heq]; linarith,
      by
        simp only [mul_zero]
        have hRpos : 0 < R := by linarith
        positivity⟩
  fk_inputs := fun R _ hR _ =>
    ⟨1, R ^ (-(1 / 8 : ℝ)), le_rfl, by norm_num,
      Real.rpow_nonneg (by linarith) _,
      by
        have hRpos : 0 < R := by linarith
        rw [← Real.rpow_natCast (R ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul hRpos.le]
        have hpos : 0 < R ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hRpos _
        have heq : (-(1 / 8 : ℝ)) * (2 : ℕ) = (-1 / 4 : ℝ) := by norm_num
        rw [heq]; linarith,
      by
        simp only [mul_zero]
        have hRpos : 0 < R := by linarith
        positivity⟩

/-- Concrete non-vacuous instance of `WallPinningBridge` (`pinRatioSq = 1`). -/
noncomputable def witnessWallPinning : WallPinningBridge where
  pinRatioSq := fun _ _ _ _ _ => 1
  C_pin := 1
  hC_pin := zero_le_one
  c_pin := 1
  hc_pin := zero_lt_one
  pin_general := fun u K nW lW DW hu0 _ hDW hK hnW hlW => by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ K := Real.one_le_rpow (by norm_num) hK
    have hexp : (1 : ℝ) ≤ Real.exp (1 * lW * (Real.exp (-(1 * DW)) + u * DW) +
        1 * nW * (DW * Real.exp (-(1 * DW)) + u * DW ^ 2)) := by
      rw [Real.one_le_exp_iff]
      have hDW_pos : 0 ≤ DW := by linarith
      have he1 : 0 ≤ Real.exp (-(1 * DW)) := (Real.exp_pos _).le
      positivity
    nlinarith

/-- Concrete non-vacuous instance of `ZigzagTubeBridge witnessNarrowStrip`
with exact Airy exponential decay `covTube u R t M = exp(-(μ + λ₁ u^{2/3}) t)`. -/
noncomputable def witnessZigzagTube : ZigzagTubeBridge witnessNarrowStrip where
  covTube := fun u _ t _ => Real.exp (-((mu + lambda1 * u ^ (2 / 3 : ℝ)) * t))
  C_tub := 0
  hC_tub := le_rfl
  tube_transfer := fun u γ hu0 hu1 hstrip => by
    have hW_le : u ^ (-9 / 8 : ℝ) ≤ u ^ (-5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
    have hW_pos : 0 ≤ u ^ (-9 / 8 : ℝ) := Real.rpow_nonneg hu0.le _
    have hW1 : (1 / 2) * u ^ (-9 / 8 : ℝ) ≤ u ^ (-9 / 8 : ℝ) := by linarith
    have hW2 : u ^ (-9 / 8 : ℝ) ≤ 2 * u ^ (-5 / 4 : ℝ) := by linarith
    have hev := hstrip (u ^ (-9 / 8 : ℝ)) hW1 hW2
    obtain ⟨_, hγ_le⟩ := hev.exists
    dsimp only [witnessNarrowStrip] at hγ_le
    refine ⟨1, 1, zero_le_one, le_rfl, fun N _ _ _ _ _ => ?_⟩
    simp only [one_mul, zero_mul, add_zero]
    apply Real.exp_le_exp.mpr
    have ht_nn : 0 ≤ (N : ℝ) * slabHeight u := by
      unfold slabHeight
      exact mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hu0.le _)
    nlinarith

/-- Concrete non-vacuous instance of `DecompositionBridge` (`sigma1 = 0`). -/
noncomputable def witnessDecomposition : DecompositionBridge where
  sigma1 := fun _ _ _ => 0
  C_fam1 := 1
  hC_fam1 := zero_le_one
  fam1_subcase_bound :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ =>
      ⟨1, 1, le_rfl, fun _ _ _ _ => by positivity⟩⟩

/-- Concrete non-vacuous instance of `PublishedScalingInputs` with exact Airy mass
`m(u) = μ + λ₁ u^{2/3}` and exact exponential covariance `covCont(u, t) = exp(-m(u) t)`. -/
noncomputable def witnessPublishedScalingInputs : PublishedScalingInputs where
  strip := witnessNarrowStrip
  dual := witnessDualDecay
  pin := witnessWallPinning
  tube := witnessZigzagTube
  decomp := witnessDecomposition
  m := fun u => mu + lambda1 * u ^ (2 / 3 : ℝ)
  m_upper := fun ε hε => by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hpos : u ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have heq : (mu + lambda1 * u ^ (2 / 3 : ℝ) - mu) / u ^ (2 / 3 : ℝ) = lambda1 := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos]
    rw [heq]; linarith
  covCont := fun u t => Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * t)
  covCont_anti := fun u hu t₁ _ t₂ _ h12 => by
    apply Real.exp_le_exp.mpr
    have hmu : 0 < mu := by unfold mu kappa; norm_num
    have hlam : 0 < lambda1 := by
      unfold lambda1 M0 kappa
      have hz := Proofs.airyFirstZero_pos
      positivity
    have hpos : 0 ≤ mu + lambda1 * u ^ (2 / 3 : ℝ) := by
      have : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
      positivity
    nlinarith
  covCont_0_nonneg := fun _ _ => (Real.exp_pos _).le
  covCont_grid_decomp := fun u hu0 hu1 N hN B_tube B_fam1 hEv => by
    obtain ⟨R, hR_tube, hR_fam1⟩ := hEv.exists
    dsimp only [witnessZigzagTube, witnessDecomposition, witnessWallPinning] at hR_tube hR_fam1 ⊢
    set t : ℝ := (N : ℝ) * slabHeight u
    have hAT_ge4 : (4 : ℝ) ≤ animalThreshold u t := by
      dsimp only [t, animalThreshold, slabHeight]
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 : u ^ (13 / 12 : ℝ) * ((N : ℝ) * u ^ (-(7 / 6 : ℝ))) =
          (N : ℝ) * u ^ (-(1 / 12 : ℝ)) := by
        have hp : u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ)) = u ^ (-(1 / 12 : ℝ)) := by
          rw [← Real.rpow_add hu0]; norm_num
        calc u ^ (13 / 12 : ℝ) * ((N : ℝ) * u ^ (-(7 / 6 : ℝ)))
            = (N : ℝ) * (u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ))) := by ring
          _ = (N : ℝ) * u ^ (-(1 / 12 : ℝ)) := by rw [hp]
      rw [h1]
      have hupow : (1 : ℝ) ≤ u ^ (-(1 / 12 : ℝ)) := by
        rw [Real.rpow_neg hu0.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hu0 _)).mpr
          (Real.rpow_le_one hu0.le hu1 (by norm_num))
      nlinarith
    have h1_lt : ((1 : ℕ) : ℝ) < animalThreshold u t := by push_cast; linarith
    have hB_tube_ge : Real.exp (-((mu + lambda1 * u ^ (2 / 3 : ℝ)) * t)) ≤ B_tube :=
      hR_tube 1 h1_lt
    have hB_tube_nn : 0 ≤ B_tube := le_trans (Real.exp_pos _).le hB_tube_ge
    have hmem1 : 1 ∈ Finset.range (Nat.floor (animalThreshold u t) + 1) := by
      rw [Finset.mem_range]
      have : 1 ≤ Nat.floor (animalThreshold u t) := Nat.le_floor (by linarith)
      omega
    have hsingleton_mem : ({(0, 0)} : Finset (ℤ × ℤ)) ∈ Proofs.rootedEightAnimals 1 := by
      rw [Proofs.mem_rootedEightAnimals_iff (le_refl 1)]
      refine ⟨by simp, by simp, fun p hp q hq => ?_⟩
      simp only [Finset.mem_singleton] at hp hq
      rw [hp, hq]
      exact ⟨0, Proofs.EightWalk.nil (by simp)⟩
    have hcard1 : (1 : ℝ) ≤ ((Proofs.rootedEightAnimals 1).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨{(0, 0)}, hsingleton_mem⟩
    have hsum_ge1 : (1 : ℝ) ≤
        ∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
          ((Proofs.rootedEightAnimals M).card : ℝ) * 1 := by
      have hterm := Finset.single_le_sum
        (f := fun M => ((Proofs.rootedEightAnimals M).card : ℝ) * (1 : ℝ))
        (fun M _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one) hmem1
      have hcard1' : (1 : ℝ) ≤ ((Proofs.rootedEightAnimals 1).card : ℝ) * 1 := by
        rw [mul_one]; exact hcard1
      exact le_trans hcard1' hterm
    have hneg_eq : -(mu + lambda1 * u ^ (2 / 3 : ℝ)) * t =
        -((mu + lambda1 * u ^ (2 / 3 : ℝ)) * t) := by ring
    rw [hneg_eq]
    calc Real.exp (-((mu + lambda1 * u ^ (2 / 3 : ℝ)) * t))
        ≤ 1 * B_tube := by rw [one_mul]; exact hB_tube_ge
      _ ≤ (∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) * 1) * B_tube :=
          mul_le_mul_of_nonneg_right hsum_ge1 hB_tube_nn
      _ ≤ (∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) * 1) * B_tube + B_fam1 := by
          linarith
  massGap_ge_of_exp_decay := fun u hu ν hν ⟨C', hC'_nn, hbd⟩ => by
    by_contra hlt
    push Not at hlt
    set m_u : ℝ := mu + lambda1 * u ^ (2 / 3 : ℝ)
    have hdiff : 0 < ν - m_u := sub_pos.mpr hlt
    set t : ℝ := max 0 ((Real.log (C' + 1) + 1) / (ν - m_u))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have h1 := hbd t ht_nn
    have h2 : C' * Real.exp (-ν * t) < Real.exp (-m_u * t) := by
      have hC1 : C' < C' + 1 := by linarith
      have hC1_pos : 0 < C' + 1 := by linarith
      have hmul : Real.log (C' + 1) + 1 ≤ (ν - m_u) * t := by
        have ht_ge : (Real.log (C' + 1) + 1) / (ν - m_u) ≤ t := le_max_right _ _
        have := (div_le_iff₀ hdiff).mp ht_ge
        linarith
      have hexp : C' + 1 < Real.exp ((ν - m_u) * t) := by
        calc C' + 1 = Real.exp (Real.log (C' + 1)) := (Real.exp_log hC1_pos).symm
          _ < Real.exp (Real.log (C' + 1) + 1) := Real.exp_lt_exp.mpr (by linarith)
          _ ≤ Real.exp ((ν - m_u) * t) := Real.exp_le_exp.mpr hmul
      have h3 : (C' + 1) * Real.exp (-ν * t) < Real.exp ((ν - m_u) * t) * Real.exp (-ν * t) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
      have h4 : Real.exp ((ν - m_u) * t) * Real.exp (-ν * t) = Real.exp (-m_u * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4] at h3
      have h5 : C' * Real.exp (-ν * t) < (C' + 1) * Real.exp (-ν * t) :=
        mul_lt_mul_of_pos_right hC1 (Real.exp_pos _)
      exact lt_trans h5 h3
    linarith

/-- Non-vacuity theorem: the full `PublishedScalingInputs` bundle is inhabited. -/
theorem exists_publishedScalingInputs : Nonempty PublishedScalingInputs :=
  ⟨witnessPublishedScalingInputs⟩

end IsingAiryLowerBound
