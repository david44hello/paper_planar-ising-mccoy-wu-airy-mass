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
# Standalone Unconditional Theorems

*McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit*

This challenge file imports Mathlib only and states two self-contained, unconditional
mathematical theorems proved in the `IsingAiryLowerBound` library (zero custom axioms,
zero custom input structures):

1. `airy_first_zero_and_mccoy_wu_rescaling` (1D Robin-slice Airy variational lower bound, Case 1
   and Case 2 for real `C¹` functions, and McCoy–Wu rescaling from the proof of Lemma 2.7(i);
   the Fock-space operator inequality `⟨u₁, (H₀ - u V_bulk) u₁⟩ ≥ μ + (λ₁ - o_u(1)) u^{2/3}` of
   Lemma 2.7(i) and parts (ii)–(iii) are omitted):
   - summability of the power series `airyF` and `airyG` on `ℝ` and `Ai''(x) = x Ai(x)` on `ℝ`;
   - existence and bounds `3/2 ≤ z₁ ≤ 39/10` (`z₁ < 4`), `Ai(-z₁) = 0`, global positivity
     `Ai(x) > 0` for all `x > -z₁`, and strict decay `Ai'(x) < 0` for all `x > 0`;
   - unconditional Dirichlet Airy Rayleigh–Ritz lower bound `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²)`
     for all `L > 0` and real `C¹` functions `φ` on `[0, L]` with `φ(0) = φ(L) = 0`;
   - exact McCoy–Wu rescaling `z₁ / (κ a_u²) = λ₁ u^{2/3}` for `u > 0` with `a_u = (2 M₀ κ u)^{-1/3}`;
   - Case 1 (`L ≤ α² / 2`) Robin-slice Airy lower bound
     `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α φ(L)²` for all `α ≥ 4`, `0 < L ≤ α² / 2`, `φ(0) = 0`;
   - Case 2 (all `L > 0`) Robin-slice Airy lower bound
     `(z₁ - (3 π)² α⁻⁴) ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α φ(L)²` for all `α ≥ 4`, `L > 0`, `φ(0) = 0`.
2. `free_fermion_reflection_and_robin_spectrum` (the spectrum, momenta, and eigenbasis of
   finite-`N` Lemma 2.2(i)–(ii) — omitting the explicit sine formula `w_m(j) = c_m sin(k_m j + θ₀(k_m))`,
   the CAR operators `b_m, b_m†`, `H₀ = R ∑ γ_m b_m† b_m`, and continuum limit Lemma 2.2(iii) —
   plus commutator `[L_N, sgn_x]` and dyadic momentum-shell operator-norm bound `(str:Sshell)`
   from Lemma 2.5(ii)–(iii)):
   - exact Kaufman/Onsager Robin boundary parameters `0 < ρ_N < ρ_0 = e^{-2β} coth β < 1` and
     `c C - 1 = cosh(2(β - β*))` for `β > β_c`, and strict positivity of `robinLaplacian N r0 rN`
     for `r0 > 0, rN ≥ 0`;
   - physical specialization (`β = β_c + 1/R`, `W ≥ 1`, `R ≥ 6`, `|N - 2 W R| ≤ 1`): Robin
     quantization `Φ(k_m) = m π`, exact printed mode spacing `k_{m+1} - k_m ≥ π / (3 W R)`,
     complete orthonormal eigenbasis `{w_m}` of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with
     eigenvalues `2 sin²(k_m / 2)`, `|w_m(j)| ≤ 2 / √(W R)`, and `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`;
   - for every `N ≥ 1` and `β > β_c`, a complete orthonormal even-parity eigenbasis
     `{ψ_S : S ⊆ Fin (N + 1), Even |S|}` of the concrete `2^N × 2^N` `(+,+)` strip transfer
     matrix `stripTransfer0 N β` with eigenvalues `Λ₀ exp(-∑_{m ∈ S} γ_m)` (`Λ₀ > 0`,
     `cosh γ_m = cosh(2(β - β*)) + 2 sin²(k_m / 2)`); the two-particle energy `γ_0 + γ_1` is
     strictly larger than `4(β - β*)`;
   - commutator `[L_N, sgn_x]` as an exact difference of two rank-one matrices (`1 ≤ x ≤ N`), and
     the dyadic momentum-shell operator-norm bound `(str:Sshell)` with constant `270` for every
     orthonormal eigenbasis `{w_m}` of `robinLaplacian N r0 rN` with `1 ≤ x ≤ N`, `1 ≤ W`, `0 < R`,
     momenta `k_m ∈ (0, π)`, spacing `≥ π / (3 W R)`, `|w_m(j)| ≤ 2 / √(W R)`, and
     `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`.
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

/-- **1D Robin-slice Airy variational lower bound (Case 1 and Case 2, for real `C¹` functions)
and McCoy–Wu rescaling from the proof of Lemma 2.7(i)** (the Fock-space operator inequality
`⟨u₁, (H₀ - u V_bulk) u₁⟩ ≥ μ + (λ₁ - o_u(1)) u^{2/3}` of Lemma 2.7(i) and parts (ii)–(iii)
are omitted). Unconditional (zero custom structures, zero custom axioms).
Hypotheses of each conjunct are explicit in its quantifier prefix:
1. Summability of `airyF x`, `airyG x`, and `Ai''(x) = x Ai(x)` for all `x ∈ ℝ`;
2. `3/2 ≤ z₁ ≤ 39/10`, `z₁ < 4`, `Ai(-z₁) = 0`, `Ai(x) > 0` for all `x > -z₁`, and
   `deriv airyAi x < 0` for all `x > 0`;
3. For every `L > 0` and real `C¹` function `φ` on `[0, L]` with `φ(0) = φ(L) = 0`,
   `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²)`;
4. For every `u > 0`, `z₁ / (κ a_u²) = λ₁ u^{2/3}` where `a_u = (2 M₀ κ u)^{-1/3}`;
5. Case 1: for all `α ≥ 4`, `0 < L ≤ α² / 2`, and real `C¹` function `φ` on `[0, L]` with `φ(0) = 0`,
   `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α φ(L)²`;
6. Case 2: for all `α ≥ 4`, `L > 0`, and real `C¹` function `φ` on `[0, L]` with `φ(0) = 0`,
   `(z₁ - (3 π)² α⁻⁴) ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²) + α φ(L)²`. -/
theorem airy_first_zero_and_mccoy_wu_rescaling :
    (∀ x : ℝ,
      Summable (fun n : ℕ => airyA n * x ^ (3 * n)) ∧
      Summable (fun n : ℕ => airyB n * x ^ (3 * n + 1)) ∧
      HasDerivAt (fun t => deriv airyAi t) (x * airyAi x) x) ∧
    ((3 / 2 : ℝ) ≤ airyFirstZero ∧ airyFirstZero ≤ 39 / 10 ∧ airyFirstZero < 4 ∧
      airyAi (-airyFirstZero) = 0 ∧
      (∀ x : ℝ, -airyFirstZero < x → 0 < airyAi x) ∧
      (∀ x : ℝ, 0 < x → deriv airyAi x < 0)) ∧
    (∀ (L : ℝ) (φ φ' : ℝ → ℝ),
      0 < L →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) ∧
    (∀ u : ℝ, 0 < u →
      let a_u := (2 * M0 * kappa * u) ^ (-(1 / 3 : ℝ))
      airyFirstZero / (kappa * a_u ^ 2) = lambda1 * u ^ (2 / 3 : ℝ)) ∧
    (∀ (α L : ℝ) (φ φ' : ℝ → ℝ), 4 ≤ α → 0 < L → L ≤ α ^ 2 / 2 →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2) ∧
    (∀ (α L : ℝ) (φ φ' : ℝ → ℝ), 4 ≤ α → 0 < L →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      (airyFirstZero - (3 * Real.pi) ^ 2 * α ^ (-(4 : ℝ))) * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        (∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) + α * φ L ^ 2) := by
  sorry

/-- **Spectrum, momenta, and eigenbasis of finite-`N` Lemma 2.2(i)–(ii), commutator `[L_N, sgn_x]`,
and dyadic momentum-shell bound `(str:Sshell)` from Lemma 2.5(ii)–(iii)** (omitting the sine
formula `w_m(j) = c_m sin(k_m j + θ₀(k_m))`, CAR operators `b_m, b_m†`, `H₀ = R ∑ γ_m b_m† b_m`,
and continuum limit Lemma 2.2(iii)). Unconditional (zero custom structures, zero custom axioms).
Hypotheses of each conjunct are explicit in its quantifier prefix:
1. For `β > β_c`, exact Robin boundary parameters satisfy `c C - 1 = cosh(2(β - β*))`,
   `ρ₀ = e^{-2β} coth β`, and `0 < ρ_N < ρ₀ < 1`;
2. Strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0, rN ≥ 0` and `v ≠ 0`;
3. Physical specialization (`β = β_c + 1/R`, `W ≥ 1`, `R ≥ 6`, `|N - 2 W R| ≤ 1`): quantized
   momenta `k_1, ..., k_{N+1} ∈ (0, π)` solving `Φ(k_m) = m π`, exact printed mode spacing
   `k_{m+1} - k_m ≥ π / (3 W R)`, and complete orthonormal eigenbasis `{w_m}` of
   `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalues `2 sin²(k_m / 2)`,
   `|w_m(j)| ≤ 2 / √(W R)`, and `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`;
4. For every `N ≥ 1` and `β > β_c`, strictly increasing `0 < k_0 < ... < k_N < π` and
   `2(β - β*) < γ_0 < ... < γ_N` with `cosh γ_m = cosh(2(β - β*)) + 2 sin²(k_m / 2)`, `Λ₀ > 0`,
   a complete orthonormal even-parity eigenbasis `{ψ_S : S ⊆ Fin (N + 1), Even |S|}` of
   `stripTransfer0 N β` with eigenvalues `Λ₀ exp(-∑_{m ∈ S} γ_m)`, and two-particle energy
   `γ_0 + γ_1 > 4(β - β*)`;
5. Commutator `[L_N, sgn_x]` as an exact difference of two rank-one matrices (`1 ≤ x ≤ N`);
6. Dyadic momentum-shell operator-norm bound `(str:Sshell)` with constant `270`: for `1 ≤ x ≤ N`,
   `1 ≤ W`, `0 < R`, momenta `k : Fin (N + 1) → ℝ` in `(0, π)` with spacing
   `k_{m+1} - k_m ≥ π / (3 W R)`, and an orthonormal eigenbasis `{w_m}` of `robinLaplacian N r0 rN`
   with eigenvalues `2 sin²(k_m / 2)`, `|w_m(j)| ≤ 2 / √(W R)`, and
   `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`, proves
   `‖P_{J_ℓ} S̃_x P_{J_j} v‖₂ ≤ 270 (min(2^j, 2^ℓ) / max(2^j, 2^ℓ))^{1/2} ‖v‖₂` for all `j, ℓ, v`
   (conjunct 3 proves these six hypotheses for `β = β_c + 1/R`, `W ≥ 1`, `R ≥ 6`, `|N - 2 W R| ≤ 1`). -/
theorem free_fermion_reflection_and_robin_spectrum :
    (∀ β : ℝ, betaC < β →
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      c * C - 1 = Real.cosh (2 * (β - betaStar β)) ∧
      ρ0 = Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β) ∧
      0 < ρN ∧ ρN < ρ0 ∧ ρ0 < 1) ∧
    (∀ (N : ℕ) (r0 rN : ℝ) (v : Fin (N + 1) → ℝ), 0 < r0 → 0 ≤ rN → v ≠ 0 →
      0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        v i * robinLaplacian N r0 rN i j * v j) ∧
    (∀ (N : ℕ) (W R : ℝ), 1 ≤ W → 6 ≤ R → |(N : ℝ) - 2 * W * R| ≤ 1 →
      let β := betaR R
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
      ∃ (k : ℕ → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
        (∀ m, 1 ≤ m → m ≤ N + 1 →
          0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi ∧
          (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m ∧
          k m ≤ Real.pi - Real.pi / (2 * (N : ℝ))) ∧
        (∀ m, 1 ≤ m → m ≤ N → Real.pi / (3 * W * R) ≤ k (m + 1) - k m) ∧
        (∀ m : Fin (N + 1),
          (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
            (2 * Real.sin (k (m.val + 1) / 2) ^ 2) • w m) ∧
        (∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0) ∧
        (∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m) ∧
        (∀ (m j : Fin (N + 1)), |w m j| ≤ 2 / Real.sqrt (W * R)) ∧
        (∀ (m j : Fin (N + 1)) (_ : 1 ≤ j.val),
          |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
            2 * k (m.val + 1) / Real.sqrt (W * R))) ∧
    (∀ (N : ℕ) (β : ℝ) (hN : 1 ≤ N), betaC < β →
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
      ∃ (k γ : Fin (N + 1) → ℝ) (Λ₀ : ℝ)
        (ψ : {S : Finset (Fin (N + 1)) // Even S.card} → (Fin N → Bool) → ℂ),
        (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi ∧ Φ (k m) = ((m.val + 1 : ℕ) : ℝ) * Real.pi) ∧
        StrictMono k ∧
        StrictMono γ ∧
        (∀ m : Fin (N + 1),
          2 * (β - betaStar β) < γ m ∧
          Real.cosh (γ m) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2) ∧
        0 < Λ₀ ∧
        (∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
          (stripTransfer0 N β).mulVec (ψ S) =
            ((Λ₀ * Real.exp (-(∑ m ∈ S.val, γ m)) : ℝ) : ℂ) • ψ S) ∧
        (∀ S₁ S₂ : {S : Finset (Fin (N + 1)) // Even S.card},
          (∑ η : Fin N → Bool, star (ψ S₁ η) * ψ S₂ η) = if S₁ = S₂ then 1 else 0) ∧
        (∀ v : (Fin N → Bool) → ℂ,
          v = ∑ S : {S : Finset (Fin (N + 1)) // Even S.card},
            (∑ η : Fin N → Bool, star (ψ S η) * v η) • ψ S) ∧
        (4 * (β - betaStar β) < γ ⟨0, Nat.zero_lt_succ N⟩ + γ ⟨1, Nat.succ_lt_succ hN⟩)) ∧
    (∀ (N x : ℕ) (r0 rN : ℝ), 1 ≤ x → x ≤ N →
      let ex : Fin (N + 1) → ℝ := fun i => if i.val = x then 1 else 0
      let exm : Fin (N + 1) → ℝ := fun i => if i.val = x - 1 then 1 else 0
      robinLaplacian N r0 rN * sgnMat N x - sgnMat N x * robinLaplacian N r0 rN =
        rankOne (ex - exm) exm - rankOne exm (ex - exm)) ∧
    (∀ (N x : ℕ) (_ : 1 ≤ x) (_ : x ≤ N) (W R r0 rN : ℝ),
      1 ≤ W → 0 < R →
      ∀ (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
        (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi) →
        (∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
          Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m) →
        (∀ m : Fin (N + 1),
          (robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m) →
        (∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0) →
        (∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R)) →
        (∀ (m j : Fin (N + 1)) (_ : 1 ≤ j.val),
          |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
            2 * k m / Real.sqrt (W * R)) →
        ∀ (j ℓ : ℕ) (v : Fin (N + 1) → ℝ),
          l2Norm ((shellProj (momShell R k ℓ) *
            reflStilde N w x * shellProj (momShell R k j)).mulVec v) ≤
            270 * (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) *
              l2Norm v) := by
  sorry

end IsingAiryLowerBound.Registry
