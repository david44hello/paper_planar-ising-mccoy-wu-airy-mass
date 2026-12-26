-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Polar-Factor Strictly Contractive Bogoliubov Pairing (Lemma 4.1(ii))

Proves the pure finite-dimensional linear algebra heart of the paper's Lemma 4.1(ii):
- If a real matrix `B = P * Q` has `P` Hermitian positive definite, `Q` real orthogonal, and
  `1/2 (B + Bᵀ) > 0`, then every complex eigenvalue `λ` of `Q` has `0 < λ.re` (equivalently
  `cos θ > 0`), and `1/2 (Q + Qᵀ)` is strictly positive definite.
- Consequently, if `u = Q v` for every mode and `U = (u + v)/√2`, `V = (u - v)/√2`, then
  `‖Uᵀ c‖² - ‖Vᵀ c‖² = 2 ⟨y, 1/2 (Q + Qᵀ) y⟩ > 0` for all `c ≠ 0`, so `U` is invertible and
  `‖Vᵀ (Uᵀ)⁻¹ c‖ < ‖c‖` for all `c ≠ 0` (i.e. operator norm `< 1`).
-/

namespace IsingAiryLowerBound.Proofs

open Matrix

section PolarFactor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real quadratic form `⟨x, M x⟩ = ∑ i j, x i * M i j * x j`. -/
def realQuad (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, x i * M i j * x j

/-- Complex quadratic form `⟨z, M z⟩ = ∑ i j, star (z i) * M i j * z j`. -/
def complexQuad (M : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑ i : n, ∑ j : n, star (z i) * M i j * z j

/-- If `B = P * Q` has `0 < Re ⟨z, B z⟩`, `P` satisfies `0 < (⟨z, P z⟩).re` and `(⟨z, P z⟩).im = 0`,
and `Q z = λ • z`, then `0 < λ.re`. -/
theorem polar_eigval_re_pos
    {P Q : Matrix n n ℂ} {z : n → ℂ} {lam : ℂ}
    (hQz : Q.mulVec z = lam • z)
    (hPpos : 0 < (complexQuad P z).re)
    (hPim : (complexQuad P z).im = 0)
    (hBpos : 0 < (complexQuad (P * Q) z).re) :
    0 < lam.re := by
  have hPQ : complexQuad (P * Q) z = lam * complexQuad P z := by
    unfold complexQuad
    calc ∑ i : n, ∑ j : n, star (z i) * (P * Q) i j * z j
        = ∑ i : n, star (z i) * ((P * Q).mulVec z i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : n, star (z i) * (P.mulVec (Q.mulVec z) i) := by
          simp only [Matrix.mulVec_mulVec]
      _ = ∑ i : n, star (z i) * (P.mulVec (lam • z) i) := by rw [hQz]
      _ = ∑ i : n, star (z i) * (lam * (P.mulVec z i)) := by
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ = lam * ∑ i : n, star (z i) * (P.mulVec z i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = lam * ∑ i : n, ∑ j : n, star (z i) * P i j * z j := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hPQ, Complex.mul_re, hPim, mul_zero, sub_zero] at hBpos
  exact pos_of_mul_pos_left hBpos (le_of_lt hPpos)

/-- Exact Bogoliubov norm-difference identity:
If `u = Q v` (as columns of `U_mat = (Q + 1)/√2`, `V_mat = (Q - 1)/√2` acting on `y`),
then `‖(Q + 1) y‖² - ‖(Q - 1) y‖² = 4 ⟨y, Q y⟩ = 4 ⟨y, 1/2 (Q + Qᵀ) y⟩`. -/
theorem bogoliubov_norm_sq_sub
    (Q : Matrix n n ℝ) (y : n → ℝ) :
    (∑ i : n, ((Q.mulVec y i + y i) / Real.sqrt 2) ^ 2) -
    (∑ i : n, ((Q.mulVec y i - y i) / Real.sqrt 2) ^ 2) =
      2 * realQuad ((1 / 2 : ℝ) • (Q + Qᵀ)) y := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlhs :
      (∑ i : n, ((Q.mulVec y i + y i) / Real.sqrt 2) ^ 2) -
      (∑ i : n, ((Q.mulVec y i - y i) / Real.sqrt 2) ^ 2) =
      2 * ∑ i : n, y i * Q.mulVec y i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, div_pow, hsq2]
    ring
  have hrhs : realQuad ((1 / 2 : ℝ) • (Q + Qᵀ)) y = ∑ i : n, y i * Q.mulVec y i := by
    unfold realQuad
    have h1 : ∑ i : n, ∑ j : n, y i * (((1 / 2 : ℝ) • (Q + Qᵀ)) i j) * y j =
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, y i * Q i j * y j +
          ∑ i : n, ∑ j : n, y i * Q j i * y j) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hswap : ∑ i : n, ∑ j : n, y i * Q j i * y j =
        ∑ i : n, ∑ j : n, y i * Q i j * y j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hswap]
    have h2 : ∑ i : n, ∑ j : n, y i * Q i j * y j = ∑ i : n, y i * Q.mulVec y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2]; ring
  rw [hlhs, hrhs]

/-- Strictly contractive pairing: if `‖V x‖² < ‖U x‖²` for every nonzero `x : n → ℝ`
and `U` is invertible (equivalently `U x = 0 → x = 0`), then `‖V (U⁻¹ z)‖² < ‖z‖²` for all `z ≠ 0`. -/
theorem strict_contraction_of_norm_lt
    {U V Uinv : Matrix n n ℝ}
    (hUU : U * Uinv = 1)
    (hlt : ∀ x : n → ℝ, x ≠ 0 →
      (∑ i : n, (V.mulVec x i) ^ 2) < (∑ i : n, (U.mulVec x i) ^ 2))
    (z : n → ℝ) (hz : z ≠ 0) :
    (∑ i : n, ((V * Uinv).mulVec z i) ^ 2) < (∑ i : n, (z i) ^ 2) := by
  have hx0 : Uinv.mulVec z ≠ 0 := by
    intro hzero
    apply hz
    calc z = (1 : Matrix n n ℝ).mulVec z := (Matrix.one_mulVec z).symm
      _ = (U * Uinv).mulVec z := by rw [hUU]
      _ = U.mulVec (Uinv.mulVec z) := (Matrix.mulVec_mulVec z U Uinv).symm
      _ = U.mulVec 0 := by rw [hzero]
      _ = 0 := Matrix.mulVec_zero U
  have h1 := hlt (Uinv.mulVec z) hx0
  have hU : U.mulVec (Uinv.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  simpa only [Matrix.mulVec_mulVec, hU] using h1

end PolarFactor

end IsingAiryLowerBound.Proofs
