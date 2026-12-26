-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Defs.Core
public import IsingAiryLowerBound.Proofs.AiryProperties
public import IsingAiryLowerBound.Proofs.StripAndLowEnergy

@[expose] public section

/-!
# Non-Vacuity Witness for `PublishedScalingInputs`

Constructs an explicit concrete model satisfying every field of `NarrowStripBridge`,
`DualDecayBridge`, `WallPinningBridge`, `ZigzagTubeBridge`, `DecompositionBridge`,
`Proofs.DenseSpectralData`, and `PublishedScalingInputs` simultaneously, proving that the
external and interface hypotheses are logically consistent and non-vacuous.
-/

namespace IsingAiryLowerBound

open Filter LatticeGibbs MeasureTheory PartTwoCore Topology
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
with exact shifted Airy exponential decay `covTube u R t M = exp(-(μ + λ₁ u^{2/3}) (max (t - 1) 0))`. -/
noncomputable def witnessZigzagTube : ZigzagTubeBridge witnessNarrowStrip where
  covTube := fun u _ t _ => Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * max (t - 1) 0)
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
    set m_u : ℝ := mu + lambda1 * u ^ (2 / 3 : ℝ)
    have hmu : 0 < mu := by unfold mu kappa; norm_num
    have hlam : 0 < lambda1 := by
      unfold lambda1 M0 kappa
      have hz := Proofs.airyFirstZero_pos
      positivity
    have hm_pos : 0 < m_u := by
      have : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
      positivity
    refine ⟨Real.exp m_u, 1, (Real.exp_pos _).le, le_rfl, fun N _ _ _ _ _ => ?_⟩
    simp only [zero_mul, add_zero]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set t : ℝ := (N : ℝ) * slabHeight u
    have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hu0.le _)
    have hmax : t - 1 ≤ max (t - 1) 0 := le_max_left _ _
    nlinarith

/-- Concrete non-vacuous instance of `DecompositionBridge` (`sigma1 = 0`). -/
noncomputable def witnessDecomposition : DecompositionBridge where
  sigma1 := fun _ _ _ => 0
  C_fam1 := 1
  hC_fam1 := zero_le_one
  fam1_subcase_bound :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ =>
      ⟨1, 1, le_rfl, fun _ _ _ _ => by positivity⟩⟩

private theorem witness_unit_state_eq (F : (Unit → Bool) → ℝ) :
    state (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0) F =
      boxMean (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0) Finset.univ F := by
  unfold state
  have hev : ∀ᶠ Λ : Finset Unit in atTop,
      boxMean (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0) Λ F =
        boxMean (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0) Finset.univ F := by
    filter_upwards [eventually_ge_atTop (Finset.univ : Finset Unit)] with Λ hΛ
    have hEq : Λ = Finset.univ := le_antisymm (Finset.subset_univ Λ) hΛ
    rw [hEq]
  exact (tendsto_const_nhds.congr' (hev.mono fun _ hΛ => hΛ.symm)).limUnder_eq

private theorem witness_unit_cov (c : ℝ) :
    cov (state (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0))
      (fun σ => c * coord () σ) (fun σ => c * coord () σ) = c ^ 2 := by
  unfold cov
  rw [witness_unit_state_eq, witness_unit_state_eq]
  unfold boxMean gibbsMean partitionFn weight interaction coord
  simp only [boxJ, boxField, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, Real.exp_zero,
    one_mul, LatticeGibbs.extend, Finset.mem_univ, ↓reduceDIte]
  let U : Finset Unit := Finset.univ
  let e : (↥U → Bool) ≃ Bool :=
    { toFun := fun σ => σ ⟨(), Finset.mem_univ ()⟩
      invFun := fun b _ => b
      left_inv := fun σ => by funext ⟨⟨⟩, _⟩; rfl
      right_inv := fun _ => rfl }
  have hsq : (∑ σ : ↥U → Bool,
      c * spin (σ ⟨(), Finset.mem_univ ()⟩) * (c * spin (σ ⟨(), Finset.mem_univ ()⟩))) =
      2 * c ^ 2 := by
    rw [Fintype.sum_equiv e
      (fun σ : ↥U → Bool => c * spin (σ ⟨(), Finset.mem_univ ()⟩) * (c * spin (σ ⟨(), Finset.mem_univ ()⟩)))
      (fun b => c * spin b * (c * spin b)) (fun _ => rfl)]
    simp [spin]; ring
  have hmean : (∑ σ : ↥U → Bool,
      c * spin (σ ⟨(), Finset.mem_univ ()⟩)) = 0 := by
    rw [Fintype.sum_equiv e
      (fun σ : ↥U → Bool => c * spin (σ ⟨(), Finset.mem_univ ()⟩))
      (fun b => c * spin b) (fun _ => rfl)]
    simp [spin]
  have hpart : (∑ _ : ↥U → Bool, (1 : ℝ)) = 2 := by
    rw [Fintype.sum_equiv e _ (fun _ => (1 : ℝ)) (fun _ => rfl)]
    norm_num
  change (∑ σ : ↥U → Bool,
      c * spin (σ ⟨(), Finset.mem_univ ()⟩) * (c * spin (σ ⟨(), Finset.mem_univ ()⟩))) /
      (∑ _ : ↥U → Bool, (1 : ℝ)) -
    ((∑ σ : ↥U → Bool, c * spin (σ ⟨(), Finset.mem_univ ()⟩)) / (∑ _ : ↥U → Bool, (1 : ℝ))) *
    ((∑ σ : ↥U → Bool, c * spin (σ ⟨(), Finset.mem_univ ()⟩)) / (∑ _ : ↥U → Bool, (1 : ℝ))) =
    c ^ 2
  rw [hsq, hmean, hpart]
  ring

noncomputable def witnessDenseSpectralData (m_u : ℝ) (hm : 0 ≤ m_u) :
    Proofs.DenseSpectralData (Measure.dirac m_u) m_u where
  S := Unit
  H := ℂ
  Labels := Unit
  I := fun _ => Unit
  x := fun _ => (1 : ℂ)
  total := by
    rw [Submodule.eq_top_iff']
    intro z
    apply Submodule.le_topologicalClosure
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fun _ : Unit => (1 : ℂ))) :=
      Submodule.subset_span ⟨(), rfl⟩
    have hz := Submodule.smul_mem _ z h1
    simpa only [smul_eq_mul, mul_one] using hz
  σ := fun _ => Measure.dirac m_u
  positive := fun _ => by
    rw [MeasureTheory.ae_iff]
    have hs : MeasurableSet {e : ℝ | ¬ (0 ≤ e)} := by
      simpa [Set.compl_def, Set.Ici] using (measurableSet_Ici (a := (0 : ℝ))).compl
    rw [Measure.dirac_apply' _ hs]
    simp [Set.indicator_of_notMem, hm]
  D := fun _ t =>
    let c : ℝ := Real.exp (-(t * m_u) / 2)
    { test := fun _ =>
        { support := Finset.univ
          a := fun _ _ => 1
          Ψ := fun f => c * f ()
          L := c
          nonneg := (Real.exp_pos _).le
          lip := fun x y => by
            simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
            rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)] }
      coupling := fun _ _ _ => 0
      boundary := fun _ => .free
      field := fun _ _ => 0
      ferro := fun _ => ⟨fun _ _ => rfl, fun _ _ => le_rfl, fun _ => summable_zero⟩
      pos := fun _ _ => le_rfl
      left := fun _ => Equiv.refl Unit
      right := fun _ => Equiv.refl Unit }
  bb := fun _ t => Real.exp (-t * m_u)
  localLimit := fun _ t _ => by
    have hheat : Spectral.heat (Measure.dirac m_u) t = Real.exp (-t * m_u) := by
      unfold Spectral.heat
      rw [MeasureTheory.integral_dirac]
    rw [hheat]
    refine tendsto_const_nhds.congr fun r => ?_
    change Real.exp (-t * m_u) =
      cov (state (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0))
        (fun σ => Real.exp (-(t * m_u) / 2) *
          ∑ x ∈ (Finset.univ : Finset Unit), (1 : ℝ) * coord (Equiv.refl Unit x) σ)
        (fun σ => Real.exp (-(t * m_u) / 2) *
          ∑ x ∈ (Finset.univ : Finset Unit), (1 : ℝ) * coord (Equiv.refl Unit x) σ)
    have hsum : (fun σ : Unit → Bool => Real.exp (-(t * m_u) / 2) *
        ∑ x ∈ (Finset.univ : Finset Unit), (1 : ℝ) * coord (Equiv.refl Unit x) σ) =
        fun σ => Real.exp (-(t * m_u) / 2) * coord () σ := by
      funext σ; simp [Finset.univ_unique]
    rw [hsum, witness_unit_cov, sq, ← Real.exp_add]
    congr 1; ring
  linearLimit := fun _ t _ => by
    refine tendsto_const_nhds.congr fun r => ?_
    change Real.exp (-t * m_u) =
      cov (state (fun _ _ : Unit => (0 : ℝ)) .free (fun _ => 0))
        (∑ x ∈ (Finset.univ : Finset Unit),
          (Real.exp (-(t * m_u) / 2) * ∑ _ : Unit, |(1 : ℝ)|) • coord (Equiv.refl Unit x))
        (∑ x ∈ (Finset.univ : Finset Unit),
          (Real.exp (-(t * m_u) / 2) * ∑ _ : Unit, |(1 : ℝ)|) • coord (Equiv.refl Unit x))
    have hB : (∑ x ∈ (Finset.univ : Finset Unit),
        (Real.exp (-(t * m_u) / 2) * ∑ _ : Unit, |(1 : ℝ)|) • coord (Equiv.refl Unit x)) =
        fun σ => Real.exp (-(t * m_u) / 2) * coord () σ := by
      funext σ; simp [Finset.univ_unique]
    rw [hB, witness_unit_cov, sq, ← Real.exp_add]
    congr 1; ring
  cover := fun _ => ⟨1, zero_le_one, fun t _ => by
    unfold Spectral.heat
    rw [MeasureTheory.integral_dirac, one_mul]⟩
  cut := fun ν => if m_u < ν then ContinuousLinearMap.id ℂ ℂ else 0
  scalar := fun ν _ => by
    by_cases h : m_u < ν
    · rw [ite_eq_left h, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_mem (show m_u ∈ Set.Iio ν from h)]
      simp
    · rw [ite_eq_right h, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (show m_u ∉ Set.Iio ν from h)]
      simp
  bottom := fun ν h => by
    rw [ite_eq_left h]
    intro h0
    have := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h0
    simp at this

/-- Concrete non-vacuous instance of `PublishedScalingInputs` with exact Airy mass
`m(u) = μ + λ₁ u^{2/3}` and Dirac spectral measure `ρ u = Measure.dirac (m u)`. -/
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
  ρ := fun u => Measure.dirac (mu + lambda1 * u ^ (2 / 3 : ℝ))
  ρ_finite := fun _ => inferInstance
  ρ_nonneg := fun u hu => by
    have hmu : 0 < mu := by unfold mu kappa; norm_num
    have hlam : 0 < lambda1 := by
      unfold lambda1 M0 kappa
      have hz := Proofs.airyFirstZero_pos
      positivity
    have hm : 0 ≤ mu + lambda1 * u ^ (2 / 3 : ℝ) := by
      have : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
      positivity
    rw [MeasureTheory.ae_iff]
    have hs : MeasurableSet {e : ℝ | ¬ (0 ≤ e)} := by
      simpa [Set.compl_def, Set.Ici] using (measurableSet_Ici (a := (0 : ℝ))).compl
    rw [Measure.dirac_apply' _ hs]
    simp [Set.indicator_of_notMem, hm]
  covR := fun u t _ => Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * max (t - 1) 0)
  gapLimit := fun u _ _ N _ => by
    dsimp only
    have hheat : Spectral.heat (Measure.dirac (mu + lambda1 * u ^ (2 / 3 : ℝ)))
        (max ((N : ℝ) * slabHeight u - 1) 0) =
        Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * max ((N : ℝ) * slabHeight u - 1) 0) := by
      unfold Spectral.heat
      rw [MeasureTheory.integral_dirac]
      congr 1; ring
    rw [hheat]
    exact tendsto_const_nhds
  gapGrid := fun u hu0 hu1 N hN => by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    intro B_tube B_fam1 hR_tube hR_fam1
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
    have hB_tube_ge : Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * max (t - 1) 0) ≤ B_tube :=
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
    calc Real.exp (-(mu + lambda1 * u ^ (2 / 3 : ℝ)) * max (t - 1) 0)
        ≤ 1 * B_tube := by rw [one_mul]; exact hB_tube_ge
      _ ≤ (∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) * 1) * B_tube :=
          mul_le_mul_of_nonneg_right hsum_ge1 hB_tube_nn
      _ ≤ (∑ M ∈ Finset.range (Nat.floor (animalThreshold u t) + 1),
            ((Proofs.rootedEightAnimals M).card : ℝ) * 1) * B_tube + B_fam1 := by
          linarith
  gapDense := fun u hu => by
    have hmu : 0 < mu := by unfold mu kappa; norm_num
    have hlam : 0 < lambda1 := by
      unfold lambda1 M0 kappa
      have hz := Proofs.airyFirstZero_pos
      positivity
    have hm : 0 ≤ mu + lambda1 * u ^ (2 / 3 : ℝ) := by
      have : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
      positivity
    exact witnessDenseSpectralData (mu + lambda1 * u ^ (2 / 3 : ℝ)) hm

/-- Non-vacuity theorem: the full `PublishedScalingInputs` bundle is inhabited. -/
theorem exists_publishedScalingInputs : Nonempty PublishedScalingInputs :=
  ⟨witnessPublishedScalingInputs⟩

end IsingAiryLowerBound
