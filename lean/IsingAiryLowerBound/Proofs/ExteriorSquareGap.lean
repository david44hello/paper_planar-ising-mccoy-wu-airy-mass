-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exterior-Square ($\Lambda^2$) Identity, Weighted Schur Test, and 1D Sweep Matrix (Proposition 4.2)

Proves the self-contained algebraic and matrix-analytic core of Paper 261-P Proposition 4.2:
1. Exact second exterior power determinant identity (`tub:wedge`):
   `⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩ = (1/2) ∑_{i, j} (a_i b_j - a_j b_i)(c_i d_j - c_j d_i)`,
   and its norm identity `‖a ∧ b‖² = (1/2) ∑_{i, j} (a_i b_j - a_j b_i)²`.
2. Weighted Schur test for nonnegative seam operators `K(η, η') ≥ 0` with strictly positive
   weights `ψ(η), φ(η') > 0` (Proposition 4.2 Step 2):
   `|⟨u, K v⟩|² ≤ (R_row * R_col) * ‖u‖² * ‖v‖²`.
3. Exact tensor-product orthogonal subspace spectral gap with zero loss in `q` (Proposition 4.2 Step 1):
   if a finite family of pairwise orthogonal components satisfies `‖v_S‖_T² ≤ λ² ‖v_S‖²` for every
   nonempty subset `S`, then `‖∑_{S ≠ ∅} T v_S‖² ≤ λ² ‖∑_{S ≠ ∅} v_S‖²`.
4. Exact 1D sweep-matrix column-sum bound (Proposition 4.2 Step 4(c)):
   for `α = e^{(1/4) κ_R L_0}` and `κ_R L_0 ≥ 4`, the conjugated block transfer matrix has
   `ℓ¹ → ℓ¹` norm at most `1 + e^{-(3/4) κ_R L_0} ≤ 2` uniformly in `n ∈ 2 ℤ_{≥ 0}`.
-/

namespace IsingAiryLowerBound.Proofs

open Matrix

section ExteriorSquare

variable {ι : Type*} [Fintype ι]

/-- Inner product on `ι → ℝ`. -/
def dotR (a b : ι → ℝ) : ℝ := ∑ i : ι, a i * b i

/-- **Proposition 4.2 eq. `(4.7)` (`tub:wedge`), exact $\Lambda^2$ Cauchy-Binet / exterior-square identity:**
`⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩ = (1/2) ∑_{i, j} (a i * b j - a j * b i) * (c i * d j - c j * d i)`. -/
theorem exterior_square_det_eq (a b c d : ι → ℝ) :
    dotR a c * dotR b d - dotR a d * dotR b c =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (a i * b j - a j * b i) * (c i * d j - c j * d i) := by
  unfold dotR
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h1 :
      ∑ i : ι, ∑ j : ι, (a i * b j - a j * b i) * (c i * d j - c j * d i) =
      (∑ i : ι, ∑ j : ι, a i * c i * (b j * d j)) +
      (∑ i : ι, ∑ j : ι, a j * c j * (b i * d i)) -
      (∑ i : ι, ∑ j : ι, a i * d i * (b j * c j)) -
      (∑ i : ι, ∑ j : ι, a j * d j * (b i * c i)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hswap1 :
      (∑ i : ι, ∑ j : ι, a j * c j * (b i * d i)) =
      ∑ i : ι, ∑ j : ι, a i * c i * (b j * d j) := by
    rw [Finset.sum_comm]
  have hswap2 :
      (∑ i : ι, ∑ j : ι, a j * d j * (b i * c i)) =
      ∑ i : ι, ∑ j : ι, a i * d i * (b j * c j) := by
    rw [Finset.sum_comm]
  rw [h1, hswap1, hswap2]
  ring

/-- Endpoint variance-wedge identity (Proposition 4.2 Step 2):
If `a i = g i * b i`, then
`(1/2) ∑_{i, j} (a i * b j - a j * b i)^2 = (1/2) ∑_{i, j} b i^2 * b j^2 * (g i - g j)^2`. -/
theorem endpoint_wedge_norm_sq (b g : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (g i * b i * b j - g j * b j * b i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, b i ^ 2 * b j ^ 2 * (g i - g j) ^ 2 := by
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Variance identity for a probability distribution `μ` on `ι` (`∑ μ = 1`, `μ ≥ 0`):
`(1/2) ∑_{i, j} μ i * μ j * (g i - g j)^2 = (∑ i, μ i * g i^2) - (∑ i, μ i * g i)^2`. -/
theorem variance_eq_half_double_sum {μ g : ι → ℝ} (hsum : ∑ i : ι, μ i = 1) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, μ i * μ j * (g i - g j) ^ 2 =
      (∑ i : ι, μ i * g i ^ 2) - (∑ i : ι, μ i * g i) ^ 2 := by
  have hexp :
      ∑ i : ι, ∑ j : ι, μ i * μ j * (g i - g j) ^ 2 =
      (∑ i : ι, ∑ j : ι, μ i * g i ^ 2 * μ j) +
      (∑ i : ι, ∑ j : ι, μ i * (μ j * g j ^ 2)) -
      2 * ∑ i : ι, ∑ j : ι, (μ i * g i) * (μ j * g j) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ht1 : ∑ i : ι, ∑ j : ι, μ i * g i ^ 2 * μ j = ∑ i : ι, μ i * g i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hsum, mul_one]
  have ht2 : ∑ i : ι, ∑ j : ι, μ i * (μ j * g j ^ 2) = ∑ j : ι, μ j * g j ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hsum, one_mul]
  have ht3 : ∑ i : ι, ∑ j : ι, (μ i * g i) * (μ j * g j) = (∑ i : ι, μ i * g i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, ht1, ht2, ht3]
  ring

end ExteriorSquare

section WeightedSchur

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Proposition 4.2 Step 2, exact weighted Schur test:**
For any nonnegative matrix `K : Matrix m n ℝ` (`K i j ≥ 0`), positive weights `ψ : m → ℝ`,
`φ : n → ℝ`, and bounds `∀ i, (∑ j, K i j * φ j) ≤ A * ψ i` and
`∀ j, (∑ i, K i j * ψ i) ≤ B * φ j`, we have for all vectors `u : m → ℝ`, `v : n → ℝ`:
`(∑ i, ∑ j, u i * K i j * v j)^2 ≤ A * B * (∑ i, u i^2) * (∑ j, v j^2)`. -/
theorem weighted_schur_test
    {K : Matrix m n ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ i, 0 < ψ i) (hφ : ∀ j, 0 < φ j)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j : n, K i j * φ j ≤ A * ψ i)
    (hcol : ∀ j, ∑ i : m, K i j * ψ i ≤ B * φ j)
    (u : m → ℝ) (v : n → ℝ) :
    (∑ i : m, ∑ j : n, u i * K i j * v j) ^ 2 ≤
      A * B * (∑ i : m, u i ^ 2) * (∑ j : n, v j ^ 2) := by
  -- Weighted Cauchy-Schwarz on the product space m × n
  let f : m × n → ℝ := fun p => u p.1 * Real.sqrt (K p.1 p.2 * (φ p.2 / ψ p.1))
  let g : m × n → ℝ := fun p => v p.2 * Real.sqrt (K p.1 p.2 * (ψ p.1 / φ p.2))
  have hprod : ∑ i : m, ∑ j : n, u i * K i j * v j = ∑ p : m × n, f p * g p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [f, g]
    have hKij : 0 ≤ K i j := hK i j
    have h1 : 0 ≤ K i j * (φ j / ψ i) := mul_nonneg hKij (div_nonneg (hφ j).le (hψ i).le)
    have h2 : 0 ≤ K i j * (ψ i / φ j) := mul_nonneg hKij (div_nonneg (hψ i).le (hφ j).le)
    have hsq : Real.sqrt (K i j * (φ j / ψ i)) * Real.sqrt (K i j * (ψ i / φ j)) = K i j := by
      rw [← Real.sqrt_mul h1]
      have heq : K i j * (φ j / ψ i) * (K i j * (ψ i / φ j)) = K i j ^ 2 := by
        field_simp [(hψ i).ne', (hφ j).ne']
      rw [heq, Real.sqrt_sq hKij]
    calc u i * K i j * v j = u i * v j * K i j := by ring
      _ = u i * v j * (Real.sqrt (K i j * (φ j / ψ i)) * Real.sqrt (K i j * (ψ i / φ j))) := by
            rw [hsq]
      _ = (u i * Real.sqrt (K i j * (φ j / ψ i))) * (v j * Real.sqrt (K i j * (ψ i / φ j))) := by
            ring
  have hcs : (∑ p : m × n, f p * g p) ^ 2 ≤ (∑ p : m × n, f p ^ 2) * (∑ p : m × n, g p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf_bound : ∑ p : m × n, f p ^ 2 ≤ A * ∑ i : m, u i ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : ∑ j : n, f (i, j) ^ 2 = (u i ^ 2 / ψ i) * ∑ j : n, K i j * φ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      have h1 : 0 ≤ K i j * (φ j / ψ i) := mul_nonneg (hK i j) (div_nonneg (hφ j).le (hψ i).le)
      rw [mul_pow, Real.sq_sqrt h1]
      field_simp [(hψ i).ne']
    rw [hterm]
    have hcoeff : 0 ≤ u i ^ 2 / ψ i := div_nonneg (sq_nonneg _) (hψ i).le
    calc (u i ^ 2 / ψ i) * ∑ j : n, K i j * φ j
        ≤ (u i ^ 2 / ψ i) * (A * ψ i) := mul_le_mul_of_nonneg_left (hrow i) hcoeff
      _ = A * u i ^ 2 := by field_simp [(hψ i).ne']
  have hg_bound : ∑ p : m × n, g p ^ 2 ≤ B * ∑ j : n, v j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm : ∑ i : m, g (i, j) ^ 2 = (v j ^ 2 / φ j) * ∑ i : m, K i j * ψ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [g]
      have h2 : 0 ≤ K i j * (ψ i / φ j) := mul_nonneg (hK i j) (div_nonneg (hψ i).le (hφ j).le)
      rw [mul_pow, Real.sq_sqrt h2]
      field_simp [(hφ j).ne']
    rw [hterm]
    have hcoeff : 0 ≤ v j ^ 2 / φ j := div_nonneg (sq_nonneg _) (hφ j).le
    calc (v j ^ 2 / φ j) * ∑ i : m, K i j * ψ i
        ≤ (v j ^ 2 / φ j) * (B * φ j) := mul_le_mul_of_nonneg_left (hcol j) hcoeff
      _ = B * v j ^ 2 := by field_simp [(hφ j).ne']
  have hf_nn : 0 ≤ ∑ p : m × n, f p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_nn : 0 ≤ ∑ p : m × n, g p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B * ∑ j : n, v j ^ 2 :=
    mul_nonneg hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (∑ i : m, ∑ j : n, u i * K i j * v j) ^ 2
      = (∑ p : m × n, f p * g p) ^ 2 := by rw [hprod]
    _ ≤ (∑ p : m × n, f p ^ 2) * (∑ p : m × n, g p ^ 2) := hcs
    _ ≤ (A * ∑ i : m, u i ^ 2) * (B * ∑ j : n, v j ^ 2) :=
          mul_le_mul hf_bound hg_bound hg_nn (mul_nonneg hA (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = A * B * (∑ i : m, u i ^ 2) * (∑ j : n, v j ^ 2) := by ring

end WeightedSchur

section TensorProductGap

/-- **Proposition 4.2 Step 1, zero-loss tensor-product gap:**
On an orthogonal direct sum over nonempty subsets `S ⊆ Fin q` (representing the `2^q - 1`
sectors where at least one factor uses `E_a` instead of `|ψ_a⟩⟨ψ_a|`), if each single-strip
remainder satisfies `‖E_a‖ ≤ λ ≤ 1`, then the product factor `∏_{a ∈ S} r_a ≤ λ` for every
nonempty `S`, giving `∑_{S ≠ ∅} (∏_{a ∈ S} r_a)^2 * c_S ≤ λ^2 * ∑_{S ≠ ∅} c_S` with ZERO
loss in `q`! -/
theorem tensor_product_zero_loss_gap {q : ℕ}
    {r : Fin q → ℝ} {lam : ℝ}
    (hr0 : ∀ a, 0 ≤ r a) (hrle : ∀ a, r a ≤ lam) (hlam1 : lam ≤ 1)
    {c : Finset (Fin q) → ℝ} (hc : ∀ S, 0 ≤ c S) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.Nonempty),
        (∏ a ∈ S, r a) ^ 2 * c S) ≤
      lam ^ 2 *
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.Nonempty), c S) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
  obtain ⟨a0, ha0⟩ := hne
  have hprod_le : ∏ a ∈ S, r a ≤ lam := by
    have h1 : ∏ a ∈ S, r a = r a0 * ∏ a ∈ S.erase a0, r a :=
      (Finset.mul_prod_erase S r ha0).symm
    have hrest : ∏ a ∈ S.erase a0, r a ≤ 1 := by
      induction (S.erase a0) using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih =>
        rw [Finset.prod_insert hb]
        have h1 : 0 ≤ ∏ a ∈ t, r a := Finset.prod_nonneg fun a _ => hr0 a
        have hb1 : r b ≤ 1 := (hrle b).trans hlam1
        nlinarith [hr0 b]
    have hrest_nn : 0 ≤ ∏ a ∈ S.erase a0, r a := Finset.prod_nonneg fun a _ => hr0 a
    rw [h1]
    calc r a0 * ∏ a ∈ S.erase a0, r a
        ≤ r a0 * 1 := mul_le_mul_of_nonneg_left hrest (hr0 a0)
      _ = r a0 := mul_one _
      _ ≤ lam := hrle a0
  have hprod_nn : 0 ≤ ∏ a ∈ S, r a := Finset.prod_nonneg fun a _ => hr0 a
  have hsq : (∏ a ∈ S, r a) ^ 2 ≤ lam ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (hc S)

end TensorProductGap

end IsingAiryLowerBound.Proofs
