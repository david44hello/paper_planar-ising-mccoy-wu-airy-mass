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
# Standalone Unconditional Theorems from Paper 261-P (v1.00)

*Sharp Airy asymptotics for the lightest particle mass in the ordered planar Ising scaling limit*

This challenge file imports Mathlib only and states three self-contained, unconditional
mathematical theorems proved in the `IsingAiryLowerBound` library (zero custom axioms,
zero custom input structures):

1. `airy_first_zero_and_mccoy_wu_rescaling` (steps from the proof of Lemma 2.7(i)):
   - summability of the power series `airyF` and `airyG` on `ℝ` and `Ai''(x) = x Ai(x)` on `ℝ`;
   - existence and bounds `3/2 ≤ z₁ ≤ 39/10` (`z₁ < 4`), `Ai(-z₁) = 0`, and `Ai(-z) > 0` on `[0, z₁)`;
   - Dirichlet Airy Rayleigh–Ritz lower bound `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²)` for `0 < L ≤ z₁`
     and real `C¹` functions `φ` on `[0, L]` with `φ(0) = φ(L) = 0`;
   - exact McCoy–Wu rescaling `z₁ / (κ a_u²) = λ₁ u^{2/3}` for `u > 0` with `a_u = (2 M₀ κ u)^{-1/3}`;
   - Case 1 improper exponential-tail integral identity on `(L, ∞)` and strict boundary inequality
     `< α b²` for `α ≥ 4`, `L ≤ α² / 2`, `b ≠ 0`;
   - Case 2 integral 1D IMS localization identity for real `C¹` functions `η₁, η₂, φ` with
     `η₁² + η₂² = 1` on `[a, b]`.
2. `free_fermion_reflection_and_robin_spectrum` (parts of Lemmas 2.2(ii), 2.5(i), and 2.5(ii),
   and steps from the proofs of Lemmas 2.2(ii), 2.5(iii), 2.6(iii), and 4.1(ii)):
   - exact Kaufman/Onsager Robin boundary parameters `0 < ρ_N < ρ_0 = e^{-2β} coth β < 1` and
     `c C - 1 = cosh(2(β - β*))` for `β > β_c`;
   - strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0, rN ≥ 0`;
   - Robin eigenmode quantization `Φ(k_m) = m π` (`1 ≤ m ≤ N + 1`, `Φ(k) = k N + θ_{ρ₀}(k) + θ_{ρ_N}(k)`),
     mode spacing `m π / (2 N) ≤ k_m ≤ π - π / (2 N)` and `k_{m+1} - k_m ≥ π / (2 N)`, and
     existence of exact unit-norm eigenvectors `v` of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with
     eigenvalue `2 sin²(k_m / 2)` obeying `|v_j| ≤ 2 / √(W R)` and `|v_j - v_{j-1}| ≤ 2 k_m / √(W R)`,
     assuming `N ≥ 3`, `0 < ρ_N < ρ_0 < 1`, `W R ≥ 4`, `|N - 2 W R| ≤ 1`, and
     `1/(1 - ρ_0) + 1/(1 - ρ_N) ≤ N` (the paper derives the last bound for large `R`, and it is not
     proved here);
   - strict gap `a < γ` when `γ ≥ 0`, `a > 0`, `0 < k < π`, and `cosh γ = cosh a + 2 sin²(k/2)`;
   - algebraic reflection decomposition (`K = -C B`): `C = (1 - K) S̃ = S̃(1 + K)`, `Kᵀ = -K`,
     `C² = 1 + Kᵀ K`, `S̃ K = -K S̃ = -B - B C B` for real symmetric anticommuting `A, B` with
     `C = A⁻¹`, `A + B = S̃`, `S̃² = 1`;
   - for `1 ≤ x ≤ N`, the commutator `[L_N, sgn_x]` as an exact difference of two rank-one matrices
     (the rank is not stated), and for `0 ≤ j₁, j₂ ≤ N` the exact two-wall reflection sum `-2 |j₂ - j₁|`;
   - summability and bounds `≤ 10 (2^j)^{1/8}` and `≤ 20 x^{1/8}` (`x ≥ 1`) for the two scalar dyadic
     sums from the proof of Lemma 2.5(iii);
   - polar-factor Bogoliubov contraction: from `B = P * Q` with `P` symmetric positive definite,
     `Q` orthogonal (`Qᵀ * Q = 1`), and `⟨x, B x⟩ > 0` for `x ≠ 0`, proves `U = (1/√2)(Q + 1)` is
     invertible and `‖(V U⁻¹) z‖₂² < ‖z‖₂²` for all `z ≠ 0` where `V = (1/√2)(Q - 1)`.
3. `klarner_animals_and_box_gauge` (gauge step of Lemma 5.1(ii) & animal count of Proposition 6.2):
   - for any flat `±1`-valued 1-cocycle `(epsH, epsV)` on `Fin (M + 1) × Fin (N + 1)`, proves
     existence of a `±1`-valued gauge function `τ` eliminating frustration on every horizontal and
     vertical edge, preserving the DRC equality condition on both horizontal and vertical edges,
     leaving the zero-field finite-volume Ising partition function invariant
     (`boxIsingPartition β J_frust = boxIsingPartition β J_0`), and multiplying every spin
     correlation by `∏_{p ∈ A} τ p` (`boxIsingExpect β J_frust A = (∏_{p ∈ A} τ p) * boxIsingExpect β J_0 A`),
     where `J_0` has the same weight `w` on every nearest-neighbor edge and `J_frust` is `J_0` times
     the edge signs `(epsH, epsV)`, for every real `β` and `w`;
   - spanning-tree exponential upper bound `≤ 64 ^ M` on the number of 8-connected rooted lattice
     animals of size `M ≥ 1` in `ℤ²` (the paper's `C₀^M`, cf. Klarner).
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

/-- Robin boundary phase function `θ_ρ(k)` on `[0, π]` (continuous when `|ρ| < 1`):
`θ_ρ(0) = 0`, `θ_ρ(π) = π`, and `θ_ρ(k) = π / 2 - arctan ((cos k - ρ) / sin k)` on `(0, π)`. -/
noncomputable def robinPhase (ρ k : ℝ) : ℝ :=
  if k ≤ 0 then 0
  else if Real.pi ≤ k then Real.pi
  else Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k)

/-- Rank-1 matrix `|u⟩⟨v|`. -/
def rankOne {n : Type*} (u v : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => u i * v j

/-- Real quadratic form `⟨x, M x⟩ = ∑_{i, j} x_i M_{i,j} x_j`. -/
def realQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j

/-- Unfrustrated nearest-neighbor coupling matrix with weight `w` on `Fin (M + 1) × Fin (N + 1)`. -/
def boxGridCoupling (M N : ℕ) (w : ℝ) :
    Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun p q =>
    if (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
       (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))
    then w else 0

/-- Frustrated nearest-neighbor coupling matrix on `Fin (M + 1) × Fin (N + 1)` with edge signs
`(epsH, epsV)`. -/
def boxFrustratedCoupling (M N : ℕ) (w : ℝ)
    (epsH : Fin M → Fin (N + 1) → ℝ) (epsV : Fin (M + 1) → Fin N → ℝ) :
    Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun p q =>
    if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then
      if hm : p.1.val < M then w * epsH ⟨p.1.val, hm⟩ p.2 else 0
    else if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then
      if hm : q.1.val < M then w * epsH ⟨q.1.val, hm⟩ p.2 else 0
    else if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then
      if hn : p.2.val < N then w * epsV p.1 ⟨p.2.val, hn⟩ else 0
    else if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then
      if hn : q.2.val < N then w * epsV p.1 ⟨q.2.val, hn⟩ else 0
    else 0

/-- Spin encoding `Bool → {-1, +1} ⊂ ℝ`. -/
def boxIsingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Zero-field finite-volume Ising Hamiltonian on `Fin (M + 1) × Fin (N + 1)`. -/
noncomputable def boxIsingHamiltonian {M N : ℕ}
    (J : Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ)
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) : ℝ :=
  -(1 / 2 : ℝ) * ∑ p : Fin (M + 1) × Fin (N + 1), ∑ q : Fin (M + 1) × Fin (N + 1),
    J p q * boxIsingSpin (ω p) * boxIsingSpin (ω q)

/-- Zero-field finite-volume Ising partition function on `Fin (M + 1) × Fin (N + 1)`. -/
noncomputable def boxIsingPartition {M N : ℕ} (β : ℝ)
    (J : Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ) : ℝ :=
  ∑ ω : Fin (M + 1) × Fin (N + 1) → Bool, Real.exp (-β * boxIsingHamiltonian J ω)

/-- Zero-field finite-volume Ising spin-product expectation `⟨∏_{p ∈ A} σ_p⟩_{β, J, 0}` on
`Fin (M + 1) × Fin (N + 1)`. -/
noncomputable def boxIsingExpect {M N : ℕ} (β : ℝ)
    (J : Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ)
    (A : Finset (Fin (M + 1) × Fin (N + 1))) : ℝ :=
  (∑ ω : Fin (M + 1) × Fin (N + 1) → Bool,
      Real.exp (-β * boxIsingHamiltonian J ω) * ∏ p ∈ A, boxIsingSpin (ω p)) /
    boxIsingPartition β J

/-- 8-adjacency in the King's graph on `ℤ × ℤ`. -/
def eightAdj (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- 8-connectedness of a finite subset `A ⊂ ℤ²` via the reflexive-transitive closure
of 8-adjacency restricted to `A`. -/
def IsEightConnectedRel (A : Finset (ℤ × ℤ)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ eightAdj p q) u v

/-- **Theorem 1 (Airy ODE, first negative zero, Dirichlet Picone spectral lower bound,
McCoy–Wu rescaling, Case 1 exponential-tail integral, and Case 2 1D integral IMS identity;
steps from the proof of Paper 261-P Lemma 2.7(i)).**
Unconditional (zero custom structures, zero custom axioms).
Hypotheses of each conjunct are explicit in its quantifier prefix:
1. Summability of `airyF x`, `airyG x`, and `Ai''(x) = x Ai(x)` for all `x ∈ ℝ`;
2. `3/2 ≤ z₁ ≤ 39/10`, `z₁ < 4`, `Ai(-z₁) = 0`, and `Ai(-z) > 0` for all `z ∈ [0, z₁)`;
3. For every `0 < L ≤ z₁` and real `C¹` function `φ` on `[0, L]` with `φ(0) = φ(L) = 0`,
   `z₁ ∫_0^L φ² ≤ ∫_0^L ((φ')² + y φ²)`;
4. For every `u > 0`, `z₁ / (κ a_u²) = λ₁ u^{2/3}` where `a_u = (2 M₀ κ u)^{-1/3}`;
5. For every `α ≥ 4`, `L ≤ α² / 2`, `b : ℝ`, with `Φ(y) = b exp(-α(y - L))`,
   `∫_{y > L} ((deriv Φ y)² + (y - z₁) (Φ y)²) = (α/2 + (L - z₁)/(2α) + 1/(4α²)) b²`,
   and strict inequality `< α b²` whenever `b ≠ 0`;
6. For `a ≤ b` and real `C¹` functions `η₁, η₂, φ` on `[a, b]` with `η₁² + η₂² = 1` on `[a, b]`,
   `∫_a^b (φ')² = ∫_a^b (η₁' φ + η₁ φ')² + ∫_a^b (η₂' φ + η₂ φ')² - ∫_a^b ((η₁')² + (η₂')²) φ²`. -/
theorem airy_first_zero_and_mccoy_wu_rescaling :
    (∀ x : ℝ,
      Summable (fun n : ℕ => airyA n * x ^ (3 * n)) ∧
      Summable (fun n : ℕ => airyB n * x ^ (3 * n + 1)) ∧
      HasDerivAt (fun t => deriv airyAi t) (x * airyAi x) x) ∧
    ((3 / 2 : ℝ) ≤ airyFirstZero ∧ airyFirstZero ≤ 39 / 10 ∧ airyFirstZero < 4 ∧
      airyAi (-airyFirstZero) = 0 ∧
      ∀ z : ℝ, 0 ≤ z → z < airyFirstZero → 0 < airyAi (-z)) ∧
    (∀ (L : ℝ) (φ φ' : ℝ → ℝ),
      0 < L → L ≤ airyFirstZero →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      ContinuousOn φ' (Set.Icc (0 : ℝ) L) →
      airyFirstZero * ∫ y in (0 : ℝ)..L, φ y ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (φ' y ^ 2 + y * φ y ^ 2)) ∧
    (∀ u : ℝ, 0 < u →
      let a_u := (2 * M0 * kappa * u) ^ (-(1 / 3 : ℝ))
      airyFirstZero / (kappa * a_u ^ 2) = lambda1 * u ^ (2 / 3 : ℝ)) ∧
    (∀ α L b : ℝ, 4 ≤ α → L ≤ α ^ 2 / 2 →
      let Φ : ℝ → ℝ := fun y => b * Real.exp (-(α * (y - L)))
      (∫ y in Set.Ioi L, ((deriv Φ y) ^ 2 + (y - airyFirstZero) * (Φ y) ^ 2) =
        (α / 2 + (L - airyFirstZero) / (2 * α) + 1 / (4 * α ^ 2)) * b ^ 2) ∧
      (b ≠ 0 →
        ∫ y in Set.Ioi L, ((deriv Φ y) ^ 2 + (y - airyFirstZero) * (Φ y) ^ 2) < α * b ^ 2)) ∧
    (∀ (a b : ℝ) (η₁ η₁' η₂ η₂' φ φ' : ℝ → ℝ), a ≤ b →
      (∀ x ∈ Set.Icc a b, η₁ x ^ 2 + η₂ x ^ 2 = 1) →
      (∀ x ∈ Set.Icc a b, HasDerivAt η₁ (η₁' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt η₂ (η₂' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) →
      ContinuousOn η₁' (Set.Icc a b) →
      ContinuousOn η₂' (Set.Icc a b) →
      ContinuousOn φ' (Set.Icc a b) →
      ∫ x in a..b, φ' x ^ 2 =
        (∫ x in a..b, (η₁' x * φ x + η₁ x * φ' x) ^ 2) +
        (∫ x in a..b, (η₂' x * φ x + η₂ x * φ' x) ^ 2) -
        (∫ x in a..b, (η₁' x ^ 2 + η₂' x ^ 2) * φ x ^ 2)) := by
  sorry

/-- **Theorem 2 (Free-fermion Robin eigenmodes and quantization, reflection decomposition,
two-wall sum, dyadic scalar sums, and polar-factor Bogoliubov contraction;
parts of Paper 261-P Lemmas 2.2(ii), 2.5(i), and 2.5(ii), and steps from the proofs of
Lemmas 2.2(ii), 2.5(iii), 2.6(iii), and 4.1(ii)).**
Unconditional (zero custom structures, zero custom axioms).
Hypotheses of each conjunct are explicit in its quantifier prefix:
1. For `β > β_c`, exact Robin boundary parameters satisfy `c C - 1 = cosh(2(β - β*))`,
   `ρ₀ = e^{-2β} coth β`, and `0 < ρ_N < ρ₀ < 1`;
2. Strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0, rN ≥ 0`;
3. For `N ≥ 3`, `0 < ρ_N < ρ_0 < 1` with `1/(1-ρ_0) + 1/(1-ρ_N) ≤ N`, `4 ≤ W R`, `|N - 2 W R| ≤ 1`,
   quantized momenta `k_1, ..., k_{N+1} ∈ (0, π)` solving `Φ(k_m) = m π`, proved mode spacing
   `m π/(2N) ≤ k_m ≤ π - π/(2N)` and `k_{m+1} - k_m ≥ π/(2N)`, and exact unit-norm eigenvectors
   `v` of `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalue `2 sin²(k_m / 2)` obeying
   `|v_j| ≤ 2 / √(W R)` and `|v_j - v_{j-1}| ≤ 2 k_m / √(W R)`;
4. Strict mass gap `a < γ` when `γ ≥ 0`, `a > 0`, `0 < k < π`, `cosh γ = cosh a + 2 sin²(k / 2)`;
5. For real symmetric anticommuting `A, B` with `C = A⁻¹`, `A + B = S̃`, `S̃² = 1`, `K = -C B`,
   proves `Kᵀ = -K`, `C = (1 - K) S̃ = S̃(1 + K)`, `S̃ K = -K S̃ = -B - B C B`, `C² = 1 + Kᵀ K`;
6. For `1 ≤ x ≤ N`, the commutator `[L_N, sgn_x]` as an exact difference of two rank-one matrices
   (the rank is not stated), and for `0 ≤ j₁, j₂ ≤ N` the exact two-wall reflection sum
   `∑_{x=1}^N (sgn_x(j₁) sgn_x(j₂) - 1) = -2 |j₂ - j₁|`;
7. Summability and bounds `≤ 10 (2^j)^{1/8}` and `≤ 20 x^{1/8}` (`x ≥ 1`) for the two scalar
   dyadic sums from the proof of Lemma 2.5(iii);
8. Polar-factor Bogoliubov contraction: for real `n × n` matrices `B = P * Q` with
   `Pᵀ = P`, `⟨x, P x⟩ > 0` for `x ≠ 0`, `Qᵀ * Q = 1`, and `⟨x, B x⟩ > 0` for `x ≠ 0`, setting
   `U = (1/√2)(Q + 1)` and `V = (1/√2)(Q - 1)`, proves `U` is invertible and
   `‖(V U⁻¹) z‖₂² < ‖z‖₂²` for all `z ≠ 0`. -/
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
    (∀ (N : ℕ) (ρ0 ρN W R : ℝ),
      3 ≤ N → 0 < ρN → ρN < ρ0 → ρ0 < 1 →
      1 / (1 - ρ0) + 1 / (1 - ρN) ≤ (N : ℝ) →
      4 ≤ W * R → |(N : ℝ) - 2 * W * R| ≤ 1 →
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
              |v j - v ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
                2 * k m / Real.sqrt (W * R)))) ∧
    (∀ γ a k : ℝ, 0 ≤ γ → 0 < a → 0 < k → k < Real.pi →
      Real.cosh γ = Real.cosh a + 2 * Real.sin (k / 2) ^ 2 → a < γ) ∧
    (∀ (n : ℕ) (A B C Stilde : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A → Bᵀ = B → A * B + B * A = 0 → C * A = 1 → A * C = 1 →
      A + B = Stilde → Stilde * Stilde = 1 →
      let K := -(C * B)
      Kᵀ = -K ∧
      C = (1 - K) * Stilde ∧ C = Stilde * (1 + K) ∧
      Stilde * K = -(K * Stilde) ∧ Stilde * K = -B - B * C * B ∧
      C * C = 1 + Kᵀ * K) ∧
    (∀ (N x : ℕ) (r0 rN : ℝ), 1 ≤ x → x ≤ N →
      let ex : Fin (N + 1) → ℝ := fun i => if i.val = x then 1 else 0
      let exm : Fin (N + 1) → ℝ := fun i => if i.val = x - 1 then 1 else 0
      robinLaplacian N r0 rN * sgnMat N x - sgnMat N x * robinLaplacian N r0 rN =
        rankOne (ex - exm) exm - rankOne exm (ex - exm)) ∧
    (∀ N j₁ j₂ : ℕ, j₁ ≤ N → j₂ ≤ N →
      ∑ x ∈ Finset.Icc 1 N, (sgnVal x j₁ * sgnVal x j₂ - 1) =
        -2 * |(j₂ : ℝ) - (j₁ : ℝ)|) ∧
    (∀ j : ℕ,
      Summable (fun ℓ : ℕ => ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)) ∧
      ∑' ℓ : ℕ, ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
        (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
        10 * ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) ∧
    (∀ x : ℝ, 1 ≤ x →
      Summable (fun j : ℕ => (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ)) ∧
      ∑' j : ℕ, (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) ≤ 20 * x ^ (1 / 8 : ℝ)) ∧
    (∀ (n : ℕ) (B P Q : Matrix (Fin n) (Fin n) ℝ),
      B = P * Q →
      Pᵀ = P →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad P x) →
      Qᵀ * Q = 1 →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad B x) →
      let U : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q + 1)
      let V : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q - 1)
      ∃ Uinv : Matrix (Fin n) (Fin n) ℝ,
        U * Uinv = 1 ∧ Uinv * U = 1 ∧
        ∀ z : Fin n → ℝ, z ≠ 0 →
          (∑ i : Fin n, ((V * Uinv).mulVec z i) ^ 2) < (∑ i : Fin n, (z i) ^ 2)) := by
  sorry

/-- **Theorem 3 (Finite-volume Ising box gauge invariance for flat `ℤ₂`-cocycles and
spanning-tree 8-connected rooted lattice animal bound, cf. Klarner; gauge step in the
proof of Lemma 5.1(ii) and animal count in the proof of Proposition 6.2).**
Unconditional (zero custom structures, zero custom axioms).
Hypotheses of each conjunct are explicit in its quantifier prefix:
1. For every `±1`-valued 1-cocycle `(epsH, epsV)` on `Fin (M + 1) × Fin (N + 1)` with
   plaquette product `1`, there exists a `±1`-valued gauge function `τ` satisfying
   `τ(i, j) τ(i, j + 1) = epsV(i, j)` and `τ(i, j) τ(i + 1, j) = epsH(i, j)`, preserving the
   DRC equality condition on both horizontal and vertical edges, leaving the finite-volume
   zero-field Ising partition function invariant (`boxIsingPartition β J_frust = boxIsingPartition β J_0`),
   and multiplying every zero-field spin correlation by `∏_{p ∈ A} τ p`
   (`boxIsingExpect β J_frust A = (∏_{p ∈ A} τ p) * boxIsingExpect β J_0 A`), where `J_0` has
   uniform nearest-neighbor edge weight `w` and `J_frust` is `J_0` times `(epsH, epsV)`, for all real `β, w`;
2. For every `M ≥ 1`, there exists a finite set `S` of finite subsets of `ℤ²` of cardinality
   `S.card ≤ 64 ^ M` containing precisely all 8-connected subsets `A ⊂ ℤ²` of size `M` with
   `(0, 0) ∈ A`. -/
theorem klarner_animals_and_box_gauge :
    (∀ (M N : ℕ) (epsH : Fin M → Fin (N + 1) → ℝ) (epsV : Fin (M + 1) → Fin N → ℝ),
      (∀ i j, epsH i j * epsH i j = 1) →
      (∀ i j, epsV i j * epsV i j = 1) →
      (∀ (i : Fin M) (j : Fin N),
        epsH i j.castSucc * epsV i.succ j * epsH i j.succ * epsV i.castSucc j = 1) →
      ∃ τ : Fin (M + 1) → Fin (N + 1) → ℝ,
        (∀ i j, τ i j * τ i j = 1) ∧
        (∀ i (j : Fin N), τ i j.castSucc * τ i j.succ = epsV i j) ∧
        (∀ (i : Fin M) j, τ i.castSucc j * τ i.succ j = epsH i j) ∧
        (∀ (i : Fin M) j (su sv : ℝ),
          epsH i j * su * sv = (τ i.castSucc j * su) * (τ i.succ j * sv) ∧
          (τ i.castSucc j * su = τ i.succ j * sv ↔ su = epsH i j * sv)) ∧
        (∀ i (j : Fin N) (su sv : ℝ),
          epsV i j * su * sv = (τ i j.castSucc * su) * (τ i j.succ * sv) ∧
          (τ i j.castSucc * su = τ i j.succ * sv ↔ su = epsV i j * sv)) ∧
        (∀ (β w : ℝ),
          boxIsingPartition β (boxFrustratedCoupling M N w epsH epsV) =
            boxIsingPartition β (boxGridCoupling M N w) ∧
          ∀ A : Finset (Fin (M + 1) × Fin (N + 1)),
            boxIsingExpect β (boxFrustratedCoupling M N w epsH epsV) A =
              (∏ p ∈ A, τ p.1 p.2) * boxIsingExpect β (boxGridCoupling M N w) A)) ∧
    (∀ M : ℕ, 1 ≤ M →
      ∃ S : Finset (Finset (ℤ × ℤ)),
        S.card ≤ 64 ^ M ∧
        ∀ A : Finset (ℤ × ℤ), A ∈ S ↔ A.card = M ∧ (0, 0) ∈ A ∧ IsEightConnectedRel A) := by
  sorry

end IsingAiryLowerBound.Registry
