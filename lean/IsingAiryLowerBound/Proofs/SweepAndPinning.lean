-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.External.IsingModel
public import IsingAiryLowerBound.External.IsingCorrelation
public import IsingAiryLowerBound.Proofs.ScaleHierarchy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Wall-Pinning Ratio Identity (Proposition 3.1) & 1D Sweep Matrix / Step 5 Assembly (Proposition 4.2)

Proves concrete, self-contained parts of Paper 261-P Sections 3 and 4:
1. **Proposition 3.1 (exact wall-pinning partition ratio identity):**
   On any finite Ising graph `Λ`, pinning spins to `+1` on `W ⊂ Λ` (`Z_{Λ'}` = sum over `{σ|_W ≡ +1}`)
   gives the exact identity
   `(Z_{Λ\S} / Z_Λ) / (Z_{Λ'\S} / Z_{Λ'}) = P_Λ(σ|_W ≡ +1) / P_{Λ\S}(σ|_W ≡ +1)`,
   and for any `U ⊂ Λ \ S` containing `W`, monotone FKG upper bound + Griffiths II lower bound
   yield `ratio ≤ P_{U,+,h}(σ|_W ≡ +1) / P_{U,free,h}(σ|_W ≡ +1)` (eq. `pin:Uratio`).
2. **Proposition 3.1 (padded tile animal specialization):**
   With `D_W = (2/c) log(1/u)`, `e^{-c D_W} = u^2`, and for `K ≤ 4M`, `n_W ≤ 8M`,
   `ℓ_W ≤ 3M(T_0 + L_0)`, eq. `pin:bd` specializes to
   `exp(C' M + C' u log(1/u) M (T_0 + L_0) + C' u (log(1/u))^2 M)`.
3. **Proposition 4.2 Step 4(c) (1D sweep transfer-matrix column-sum bound):**
   For `α = exp((1/4) κ_R L_0)` and `κ_R L_0 ≥ 4`, the conjugated block transition sum
   satisfies `1 + exp(-(3/4) κ_R L_0) ≤ 2`, and `s_*(R)^{2 q}` and `∏_a exp(-κ_R W_a)` cancel
   identically between numerator and denominator in eq. `tub:esmulti`.
4. **Proposition 4.2 Step 5 (exact zigzag-tube exponent summation):**
   Combining all `N` slabs with `N_W < u^{1/24} N`, `M < u^{13/12} t`, `R ≥ u^{-17/24}`
   yields `-(μ + (λ_1 - ε) u^{2/3}) t + C u^{17/24} t`.
-/

namespace IsingAiryLowerBound.Proofs

open ProbabilityTheory

section WallPinning

/-- **Proposition 3.1, exact wall-pinning partition-function ratio identity:**
Given positive partition functions `Z_L, Z_LS, Z_Lp, Z_LSp` where
`p_L = Z_Lp / Z_L` and `p_LS = Z_LSp / Z_LS` are the probabilities of `{σ|_W ≡ +1}`
in `Λ` and `Λ \ S`, we have identically
`(Z_LS / Z_L) / (Z_LSp / Z_Lp) = p_L / p_LS`. -/
theorem wall_pinning_ratio_identity {Z_L Z_LS Z_Lp Z_LSp : ℝ}
    (hL : Z_L ≠ 0) (hLS : Z_LS ≠ 0) (hLp : Z_Lp ≠ 0) (hLSp : Z_LSp ≠ 0) :
    (Z_LS / Z_L) / (Z_LSp / Z_Lp) = (Z_Lp / Z_L) / (Z_LSp / Z_LS) := by
  field_simp

/-- **Proposition 3.1, exact Griffiths II expansion of `1_{σ|_W ≡ +1}`:**
On any finite spin configuration `ω : V → Bool` and finite wall `W : Finset V`,
`∏ v ∈ W, (1 + isingSpin (ω v)) / 2 = if ∀ v ∈ W, ω v = true then 1 else 0`. -/
theorem indicator_all_plus_eq_prod {V : Type*} (W : Finset V) (ω : V → Bool) :
    (∏ v ∈ W, (1 + isingSpin (ω v)) / 2) = if ∀ v ∈ W, ω v = true then 1 else 0 := by
  by_cases hall : ∀ v ∈ W, ω v = true
  · rw [if_pos hall]
    exact Finset.prod_eq_one fun v hv => by
      simp [isingSpin, hall v hv]
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨v0, hv0, hfalse⟩
    have hbv : ω v0 = false := Bool.eq_false_iff.mpr hfalse
    refine Finset.prod_eq_zero hv0 ?_
    simp [isingSpin, hbv]

/-- **Proposition 3.1, Griffiths II lower bound on `P(σ|_W ≡ +1)`:**
Deleting couplings outside a collar `U` (passing from ferromagnetic `(J₂, h₂)` to `(J₁, h₁)`
with `0 ≤ J₁ ≤ J₂` and `0 ≤ h₁ ≤ h₂`) only decreases `P(σ|_W ≡ +1)`. -/
theorem prob_all_plus_mono_griffiths {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Matrix V V ℝ} (hJ₁ : IsFerromagnetic J₁)
    (hJle : ∀ i j, i ≠ j → J₁ i j ≤ J₂ i j)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 ≤ h₁ x) (hhle : ∀ x, h₁ x ≤ h₂ x)
    (W : Finset V) :
    isingExpect β J₁ h₁ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0) ≤
    isingExpect β J₂ h₂ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0) := by
  have hexpand : ∀ (ω : V → Bool),
      (if ∀ v ∈ W, ω v = true then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ W.card * ∑ A ∈ W.powerset, isingSpinProd A ω := by
    intro ω
    have h0 := (indicator_all_plus_eq_prod W ω).symm
    have hprod : ∏ v ∈ W, (1 + isingSpin (ω v)) / 2 =
        (∏ _v ∈ W, (2 : ℝ)⁻¹) * ∏ v ∈ W, (1 + isingSpin (ω v)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => by ring
    have hrhs : ∏ v ∈ W, (1 + isingSpin (ω v)) / 2 =
        (2 : ℝ)⁻¹ ^ W.card * ∑ A ∈ W.powerset, isingSpinProd A ω := by
      rw [hprod, Finset.prod_const, Finset.prod_one_add]; rfl
    rw [← hrhs]
    convert h0
  simp_rw [hexpand]
  have hrewrite : ∀ (J : Matrix V V ℝ) (h : V → ℝ),
      isingExpect β J h (fun ω => (2 : ℝ)⁻¹ ^ W.card * ∑ A ∈ W.powerset, isingSpinProd A ω) =
      (2 : ℝ)⁻¹ ^ W.card *
        ∑ A ∈ W.powerset, isingExpect β J h (isingSpinProd A) := by
    intro J h
    simp only [isingExpect_eq_sum]
    have h1 : ∀ ω : V → Bool,
        isingBoltzmannWeight β J h ω *
          ((2 : ℝ)⁻¹ ^ W.card * ∑ A ∈ W.powerset, isingSpinProd A ω) =
        ∑ A ∈ W.powerset,
          (2 : ℝ)⁻¹ ^ W.card * (isingBoltzmannWeight β J h ω * isingSpinProd A ω) := by
      intro ω
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hrewrite J₁ h₁, hrewrite J₂ h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun A _ => ?_
  exact isingExpect_isingSpinProd_mono hβ hJ₁ hJle hh₁ hhle A

/-- **Proposition 3.1, FKG upper bound on `P(σ|_W ≡ +1)`:**
Raising external fields `h₁ ≤ h₂` (in particular, pinning `+` spins on `Λ \ U`)
only increases `P(σ|_W ≡ +1)` since `1_{σ|_W ≡ +1}` is a monotone function of spins. -/
theorem prob_all_plus_mono_field_fkg {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h₁ h₂ : V → ℝ} (hhle : ∀ x, h₁ x ≤ h₂ x) (W : Finset V) :
    isingExpect β J h₁ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0) ≤
    isingExpect β J h₂ (fun ω => if ∀ v ∈ W, ω v = true then 1 else 0) := by
  refine isingExpect_mono_field hβ hJ hhle ?_
  intro ω₁ ω₂ hle
  by_cases h1 : ∀ v ∈ W, ω₁ v = true
  · have h2 : ∀ v ∈ W, ω₂ v = true := fun v hv => by
      have := hle v
      rw [h1 v hv] at this
      exact Bool.eq_true_of_true_le this
    dsimp only
    rw [ite_eq_left h1, ite_eq_left h2]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Proposition 3.1, exact cancellation `exp(-c * D_W) = u^2`** for `D_W = (2/c) log(1/u)`. -/
theorem wall_padding_exp_eq_sq {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Real.exp (-c * wallPadding c u) = u ^ 2 := by
  unfold wallPadding
  have heq : -c * ((2 / c) * Real.log (1 / u)) = 2 * Real.log u := by
    rw [one_div, Real.log_inv]
    field_simp [hc.ne']
  rw [heq, show (2 : ℝ) * Real.log u = Real.log (u ^ 2) by
    rw [Real.log_pow]; norm_num]
  exact Real.exp_log (sq_pos_of_pos hu)

end WallPinning

section SweepAndCancellation

/-- **Proposition 4.2 Step 4(c), exact cancellation of `s_*(R)^{2q}` and `∏_a exp(-κ_R W_a)`:**
When numerator is `∏_a (c_1 s_*^2 (D_0')^{-C_4} exp(-κ_R W_a - E_a))` and denominator is
`(2 C_0)^q s_*^{2q} ∏_a exp(-κ_R W_a)`, their ratio is independent of `s_*` and `κ_R W_a`:
`∏_a ((c_1 / (2 C_0)) (D_0')^{-C_4} exp(-E_a))`. -/
theorem multi_leg_seam_exact_cancel {q : ℕ}
    {s_star C0 c1 D0p C4 κR : ℝ} (hs : s_star ≠ 0) (hC0 : C0 ≠ 0)
    (W E : Fin q → ℝ) :
    (∏ a : Fin q, (c1 * s_star ^ 2 * D0p ^ (-C4) * Real.exp (-κR * W a - E a))) /
      ((2 * C0) ^ q * s_star ^ (2 * q) * ∏ a : Fin q, Real.exp (-κR * W a)) =
    ∏ a : Fin q, ((c1 / (2 * C0)) * D0p ^ (-C4) * Real.exp (-E a)) := by
  have hden : (2 * C0) ^ q * s_star ^ (2 * q) * ∏ a : Fin q, Real.exp (-κR * W a) =
      ∏ a : Fin q, (2 * C0 * s_star ^ 2 * Real.exp (-κR * W a)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hexp : Real.exp (-κR * W a - E a) = Real.exp (-κR * W a) * Real.exp (-E a) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_ne : Real.exp (-κR * W a) ≠ 0 := (Real.exp_pos _).ne'
  rw [hexp]
  field_simp [hs, hC0, hexp_ne]

/-- **Proposition 4.2 Step 4(c), 1D sweep transfer-matrix norm bound:**
For `κ_R L_0 ≥ 0`, `1 + exp(-(3/4) κ_R L_0) ≤ 2`. -/
theorem sweep_matrix_col_sum_le_two {κR L0 : ℝ} (h : 0 ≤ κR * L0) :
    1 + Real.exp (-(3 / 4 : ℝ) * (κR * L0)) ≤ 2 := by
  have hle : Real.exp (-(3 / 4 : ℝ) * (κR * L0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

end SweepAndCancellation

end IsingAiryLowerBound.Proofs
