-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Concrete Airy Function and First Negative Zero

Defines the real Airy function of the first kind `Ai(x)` via its standard entire power series
(DLMF 9.4.1) and its first positive negative-axis zero `z₁ := inf {z > 0 | Ai(-z) = 0}`
(`-z₁ ≈ -2.338107`).
-/

namespace IsingAiryLowerBound

open scoped Real

/-- Even-index Airy power series coefficients: `a₀ = 1`, `a_{n+1} = a_n / ((3n+3)(3n+2))`. -/
noncomputable def airyA : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyA n / (((3 * (n + 1) : ℕ) : ℝ) * (((3 * (n + 1) - 1 : ℕ) : ℝ)))

/-- Odd-index Airy power series coefficients: `b₀ = 1`, `b_{n+1} = b_n / ((3n+4)(3n+3))`. -/
noncomputable def airyB : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyB n / (((3 * (n + 1) + 1 : ℕ) : ℝ) * (((3 * (n + 1) : ℕ) : ℝ)))

/-- Fundamental Airy solution `f(x) = ∑_{n≥0} a_n x^{3n}` with `f(0) = 1`, `f'(0) = 0`. -/
noncomputable def airyF (x : ℝ) : ℝ := ∑' n : ℕ, airyA n * x ^ (3 * n)

/-- Fundamental Airy solution `g(x) = ∑_{n≥0} b_n x^{3n+1}` with `g(0) = 0`, `g'(0) = 1`. -/
noncomputable def airyG (x : ℝ) : ℝ := ∑' n : ℕ, airyB n * x ^ (3 * n + 1)

/-- Standard Airy normalization constant `c₁ = 1 / (3^{2/3} Γ(2/3)) = Ai(0)`. -/
noncomputable def airyC1 : ℝ := ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3))⁻¹

/-- Standard Airy normalization constant `c₂ = 1 / (3^{1/3} Γ(1/3)) = -Ai'(0)`. -/
noncomputable def airyC2 : ℝ := ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))⁻¹

/-- Real Airy function of the first kind `Ai(x) = c₁ f(x) - c₂ g(x)`. -/
noncomputable def airyAi (x : ℝ) : ℝ := airyC1 * airyF x - airyC2 * airyG x

/-- Magnitude `z₁ > 0` of the first (largest) negative zero `-z₁` of `Ai` (`z₁ ≈ 2.338107`). -/
noncomputable def airyFirstZero : ℝ := sInf {z : ℝ | 0 < z ∧ airyAi (-z) = 0}

theorem airyA_pos (n : ℕ) : 0 < airyA n := by
  induction n with
  | zero => simp [airyA]
  | succ k ih =>
    simp only [airyA]
    have h1 : (0 : ℝ) < ((3 * (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((3 * (k + 1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

theorem airyB_pos (n : ℕ) : 0 < airyB n := by
  induction n with
  | zero => simp [airyB]
  | succ k ih =>
    simp only [airyB]
    positivity

theorem airyC1_pos : 0 < airyC1 := by
  unfold airyC1
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h2 : (0 : ℝ) < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  exact inv_pos.mpr (mul_pos h1 h2)

theorem airyC2_pos : 0 < airyC2 := by
  unfold airyC2
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h2 : (0 : ℝ) < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  exact inv_pos.mpr (mul_pos h1 h2)

end IsingAiryLowerBound
