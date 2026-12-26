-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Standalone Registry Definitions

Tactic-free Mathlib-only definitions matching `RegistryChallenge.lean` verbatim in order
for `IsingAiryLowerBound.Paper.Registry`.
-/

namespace IsingAiryLowerBound.Registry

open scoped Real Matrix

/-- Even-index Airy power series coefficients: `a₀ = 1`, `a_{n+1} = a_n / ((3n+3)(3n+2))`. -/
noncomputable def airyA : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyA n / (((3 * (n + 1) : ℕ) : ℝ) * (((3 * (n + 1) - 1 : ℕ) : ℝ)))

/-- Odd-index Airy power series coefficients: `b₀ = 1`, `b_{n+1} = b_n / ((3n+4)(3n+3))`. -/
noncomputable def airyB : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyB n / (((3 * (n + 1) + 1 : ℕ) : ℝ) * (((3 * (n + 1) : ℕ) : ℝ)))

/-- Fundamental Airy solution `f(x) = ∑_{n≥0} a_n x^{3n}`. -/
noncomputable def airyF (x : ℝ) : ℝ := ∑' n : ℕ, airyA n * x ^ (3 * n)

/-- Fundamental Airy solution `g(x) = ∑_{n≥0} b_n x^{3n+1}`. -/
noncomputable def airyG (x : ℝ) : ℝ := ∑' n : ℕ, airyB n * x ^ (3 * n + 1)

/-- Standard Airy constant `c₁ = 1 / (3^{2/3} Γ(2/3)) = Ai(0)`. -/
noncomputable def airyC1 : ℝ := ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3))⁻¹

/-- Standard Airy constant `c₂ = 1 / (3^{1/3} Γ(1/3)) = -Ai'(0)`. -/
noncomputable def airyC2 : ℝ := ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))⁻¹

/-- Real Airy function of the first kind `Ai(x) = c₁ f(x) - c₂ g(x)`. -/
noncomputable def airyAi (x : ℝ) : ℝ := airyC1 * airyF x - airyC2 * airyG x

/-- First positive number `z₁` such that `Ai(-z₁) = 0`. -/
noncomputable def airyFirstZero : ℝ := sInf {z : ℝ | 0 < z ∧ airyAi (-z) = 0}

/-- Planar Ising critical inverse temperature `β_c = (1/2) log(1 + √2)`. -/
noncomputable def betaC : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

/-- Near-critical inverse temperature `β_R = β_c + 1 / R`. -/
noncomputable def betaR (R : ℝ) : ℝ := betaC + 1 / R

/-- Kramers–Wannier dual inverse temperature `β*(β) = (1/2) log(coth β)`. -/
noncomputable def betaStar (β : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)

/-- Exact single-wall interface tension `κ = 4`. -/
def kappa : ℝ := 4

/-- Exact spontaneous magnetization amplitude `M₀ = (8 √2)^{1/8}`. -/
noncomputable def M0 : ℝ := (8 * Real.sqrt 2) ^ (1 / 8 : ℝ)

/-- McCoy–Wu first-level Airy coefficient `λ₁ = z₁ (2 M₀)^{2/3} κ^{-1/3}`. -/
noncomputable def lambda1 : ℝ :=
  airyFirstZero * (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ))

/-- Diagonal reflection `sgn_x(j) = -1` for `j < x` and `+1` for `j ≥ x`. -/
def sgnVal (x j : ℕ) : ℝ := if j < x then -1 else 1

/-- Diagonal reflection matrix `sgn_x` on `Fin (N + 1)`. -/
def sgnMat (N x : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun j : Fin (N + 1) => sgnVal x j.val)

/-- Exact `(N + 1) × (N + 1)` Robin Laplacian `L_N` of Lemma 2.2(ii). -/
noncomputable def robinLaplacian (N : ℕ) (r0 rN : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j =>
    (if i = j then
      ((if i.val < N then (1 / 2 : ℝ) else 0) +
       (if 0 < i.val then (1 / 2 : ℝ) else 0) +
       (if i.val = 0 then r0 / 2 else 0) +
       (if i.val = N then rN / 2 else 0))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℝ)
    else 0)

/-- Continuous Robin boundary phase function `θ_ρ(k)` on `[0, π]`:
`θ_ρ(0) = 0`, `θ_ρ(π) = π`, and `θ_ρ(k) = π / 2 - arctan ((cos k - ρ) / sin k)` on `(0, π)`. -/
noncomputable def robinPhase (ρ k : ℝ) : ℝ :=
  if k ≤ 0 then 0
  else if Real.pi ≤ k then Real.pi
  else Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k)

/-- Rank-1 matrix `|u⟩⟨v|`. -/
def rankOne {n : Type*} (u v : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => u i * v j

/-- Spin encoding `Bool → {-1, +1} ⊂ ℝ`. -/
def boxIsingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Vertical row bond energy for an `N`-spin strip row with pinned `+` boundary spins
at both ends (`σ_0 = +1` and `σ_{N+1} = +1`). -/
noncomputable def stripRowEnergy {N : ℕ} (η : Fin N → Bool) : ℝ :=
  let σ : Fin (N + 1) → Bool := Fin.cons true η
  (∑ j : Fin N, boxIsingSpin (σ j.castSucc) * boxIsingSpin (σ j.succ)) +
    boxIsingSpin (σ ⟨N, Nat.lt_succ_self N⟩) * boxIsingSpin (σ ⟨0, Nat.zero_lt_succ N⟩)

/-- Concrete `2^N × 2^N` symmetric `(+,+)` Ising strip transfer matrix `T₀` on `(Fin N → Bool) → ℂ`
at inverse temperature `β`. -/
noncomputable def stripTransfer0 (N : ℕ) (β : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun η₁ η₂ =>
    (Real.exp ((β / 2) * stripRowEnergy η₁) : ℂ) *
      (∏ j : Fin N,
        if η₁ j = η₂ j then (Real.cosh (betaStar β) : ℂ) else (Real.sinh (betaStar β) : ℂ)) *
      (Real.exp ((β / 2) * stripRowEnergy η₂) : ℂ)

/-- Euclidean `ℓ²` norm on `Fin M → ℝ`. -/
noncomputable def l2Norm {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, v i ^ 2)

/-- Diagonal orthogonal projection onto a subset `J : Finset (Fin M)`. -/
def shellProj {M : ℕ} (J : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i : Fin M => if i ∈ J then (1 : ℝ) else 0

/-- Reflection matrix `S̃_x` in the Robin eigenbasis `{w_m}`: `(S̃_x)_{m, n} = ⟨w_m, sgn_x w_n⟩`. -/
noncomputable def reflStilde (N : ℕ) (w : Fin (N + 1) → Fin (N + 1) → ℝ) (x : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n => dotProduct (w m) ((sgnMat N x).mulVec (w n))

/-- Dyadic momentum shell `J_j ⊆ Fin (N + 1)` at scale `R` for momenta `k : Fin (N + 1) → ℝ`. -/
noncomputable def momShell {N : ℕ} (R : ℝ) (k : Fin (N + 1) → ℝ) (j : ℕ) : Finset (Fin (N + 1)) :=
  if j = 0 then
    Finset.univ.filter fun m : Fin (N + 1) => R * k m ≤ 2 * kappa
  else
    Finset.univ.filter fun m : Fin (N + 1) =>
      (2 : ℝ) ^ j * kappa < R * k m ∧ R * k m ≤ (2 : ℝ) ^ (j + 1) * kappa

end IsingAiryLowerBound.Registry
