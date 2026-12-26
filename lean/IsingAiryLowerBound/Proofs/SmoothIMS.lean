-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth IMS Localization Identity and Resolvent/Headroom Inequalities (Lemma 2.4 & Theorem 2.1)

Proves the self-contained operator-algebraic and analytic steps of Paper 261-P Lemma 2.4
and Theorem 2.1:
1. Exact operator IMS identity: if `X^2 + Y^2 = 1`, then
   `T = X * T * X + Y * T * Y + (1/2) * ([X, [X, T]] + [Y, [Y, T]])` identically in any ring
   over `ℝ` (in particular for finite-dimensional matrices).
2. Exact off-diagonal IMS identity `χ₁² + (1 - χ₂)² = 2 (1 - χ₂)` whenever `χ₁² + χ₂² = 1`.
3. Exact discrete resolvent kernel bound `e^{-t} / (1 - e^{-t/2}) ≤ 2 e^{-t} / (1 - e^{-t})`
   for all `t > 0`.
4. Exact elementary logarithm bound `-R * log(1 - a / R) ≥ a` for `0 < a < R` (Theorem 2.1).
-/

namespace IsingAiryLowerBound.Proofs

open Matrix

section OperatorIMS

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutator `[A, B] = A * B - B * A` of square matrices. -/
def matComm (A B : Matrix n n ℝ) : Matrix n n ℝ := A * B - B * A

/-- **Lemma 2.4, exact operator IMS identity:**
For any matrices `X, Y, T` with `X * X + Y * Y = 1`,
`T = X * T * X + Y * T * Y + (1/2) • ([X, [X, T]] + [Y, [Y, T]])`. -/
theorem operator_ims_identity {X Y T : Matrix n n ℝ} (hXY : X * X + Y * Y = 1) :
    T = X * T * X + Y * T * Y +
      (1 / 2 : ℝ) • (matComm X (matComm X T) + matComm Y (matComm Y T)) := by
  have h1 : matComm X (matComm X T) = X * X * T - (2 : ℝ) • (X * T * X) + T * (X * X) := by
    unfold matComm
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    ring
  have h2 : matComm Y (matComm Y T) = Y * Y * T - (2 : ℝ) • (Y * T * Y) + T * (Y * Y) := by
    unfold matComm
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    ring
  rw [h1, h2]
  have hsumL : X * X * T + Y * Y * T = T := by
    rw [← Matrix.add_mul, hXY, Matrix.one_mul]
  have hsumR : T * (X * X) + T * (Y * Y) = T := by
    rw [← Matrix.mul_add, hXY, Matrix.mul_one]
  ext i j
  have hLij := congrFun (congrFun hsumL i) j
  have hRij := congrFun (congrFun hsumR i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hLij hRij ⊢
  linarith

end OperatorIMS

section AnalyticBounds

/-- Exact partition-of-unity identity `χ₁² + (1 - χ₂)² = 2 (1 - χ₂)` when `χ₁² + χ₂² = 1`. -/
theorem ims_eta_identity {χ₁ χ₂ : ℝ} (h : χ₁ ^ 2 + χ₂ ^ 2 = 1) :
    χ₁ ^ 2 + (1 - χ₂) ^ 2 = 2 * (1 - χ₂) := by
  nlinarith

/-- **Section 2.3, exact discrete resolvent kernel inequality:**
For every `t > 0`, `exp(-t) / (1 - exp(-t/2)) ≤ 2 * exp(-t) / (1 - exp(-t))`. -/
theorem discrete_resolvent_kernel_le {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / (1 - Real.exp (-(t / 2))) ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t)) := by
  have he1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he1_pos : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have he2_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hsq : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hfac : 1 - Real.exp (-t) = (1 - Real.exp (-(t / 2))) * (1 + Real.exp (-(t / 2))) := by
    rw [hsq]; ring
  rw [hfac, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
  have hprod : 0 < Real.exp (-t) * (1 - Real.exp (-(t / 2))) := mul_pos he2_pos (by linarith)
  nlinarith

/-- Exact elementary spectral gap lower bound used in Theorem 2.1:
if `0 < R` and `a < R`, then `-R * log (1 - a / R) ≥ a`. -/
theorem neg_mul_log_one_sub_div_ge {R a : ℝ} (hR : 0 < R) (haR : a < R) :
    a ≤ -R * Real.log (1 - a / R) := by
  have hpos : 0 < 1 - a / R := by
    rw [sub_pos, div_lt_one hR]; exact haR
  have hlog : Real.log (1 - a / R) ≤ -(a / R) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmul : R * Real.log (1 - a / R) ≤ R * (-(a / R)) :=
    mul_le_mul_of_nonneg_left hlog hR.le
  have hsimp : R * (-(a / R)) = -a := by field_simp [hR.ne']
  linarith

end AnalyticBounds

end IsingAiryLowerBound.Proofs
