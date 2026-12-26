-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.StripFreeFermion
public import IsingAiryLowerBound.Proofs.TwoWallReflAndShells
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Concrete Majorana Reflection Operator, Rank-2 `[M₂, S_x]`, Telescoping, and `H₂` Action (Lemma 2.5(i)–(ii))

Constructs the concrete Majorana reflection machinery on the finite-`N` `(+,+)` strip transfer
matrix `stripTransfer0 N β` and Kaufman matrix `kaufmanM2 N β`:
1. The concrete spin operator `spinOpX N x = σ_0^z σ_x^z` on `H_{N+1}` (intertwined with `σ_x^z`
   on `H_N` by `stripIso N`) and its exact Bogoliubov conjugation on `jwGammaTilde N`:
   `spinOpX N x * γ̃_a * spinOpX N x = (matSx2 N x a a) • γ̃_a`;
2. The concrete `(2N+2)` orthonormal eigenbasis `{ePlus m, eMinus m}` of `kaufmanM2 N β` built from
   any orthonormal eigenbasis `(k, w)` of `robinLaplacian N (1 - ρ0) (1 - ρN)`, and the concrete
   `(N+1) × (N+1)` real reflection matrices `reflA`, `reflB`, `reflStilde`;
3. Exact proofs of `reflAᵀ = reflA`, `reflBᵀ = reflB`, `reflA + reflB = reflStilde`,
   `reflStilde² = 1`, `reflA² + reflB² = 1`, `reflA * reflB + reflB * reflA = 0`;
4. Exact rank-2 commutators `[kaufmanM2 N β, matSx2 N x]` and `[matSx2 N x, kaufmanM2Inv N β]`
   (eq. `str:Mcomm`), exact infinite telescoping `HasSum` representations of `reflB` (eq. `str:Btel`),
   and Parseval bounds for `S₂^{±1/2} e_{2x-1}, S₂^{±1/2} e_{2x}` (eq. `str:parseval`);
5. Exact Fock-space Bogoliubov conjugation of `b_m, b_m†` by `spinOpX N x`, exact annihilation
   `(b_m - ∑_n K_{mn} b_n†) |Φ_x⟩ = 0`, and exact two-particle matrix-element identity (eq. `str:bb2`):
   `⟨Ω₀, b_n b_m σ_x^z u_1⟩ = m_x (C_x U C_x)_{mn} + m_x ⟨K_x, u_1⟩ (K_x)_{mn}`.
-/

namespace IsingAiryLowerBound.Proofs

open Matrix BigOperators

/-! ### Section 1: Concrete Spin-Reflection Operator `σ_0^z σ_x^z` and Bogoliubov Conjugation -/

/-- Spin-reflection operator `σ_0^z σ_x^z` on `H_{N+1}` (`(Fin (N+1) → Bool) → ℂ`). -/
def spinOpX (N : ℕ) (x : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  sigmaZ ⟨0, Nat.zero_lt_succ N⟩ * sigmaZ x

/-- Diagonal Majorana reflection matrix `𝒮_x = diag(-1_{a < 2x} + 1_{a ≥ 2x})` on `Fin (2*(N+1))`. -/
def matSx2 (N x : ℕ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.diagonal fun a : Fin (2 * (N + 1)) => if a.val < 2 * x then (-1 : ℝ) else 1

theorem spinOpX_eq_monomial (N : ℕ) (x : Fin (N + 1)) :
    spinOpX N x = monomialMat id (fun σ => sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x)) := by
  unfold spinOpX sigmaZ
  rw [monomialMat_mul]; rfl

theorem spinOpX_sq (N : ℕ) (x : Fin (N + 1)) : spinOpX N x * spinOpX N x = 1 := by
  rw [spinOpX_eq_monomial, monomialMat_mul, ← monomialMat_one]
  congr 1; funext σ
  simp only [id_eq]
  calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
        (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x))
      = (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
        (sBit (σ x) * sBit (σ x)) := by ring
    _ = 1 * 1 := by rw [sBit_mul_self, sBit_mul_self]
    _ = 1 := one_mul 1

theorem spinOpX_conjTranspose (N : ℕ) (x : Fin (N + 1)) : (spinOpX N x)ᴴ = spinOpX N x := by
  rw [spinOpX_eq_monomial, monomialMat_conjTranspose_of_invol (fun _ => rfl)]
  congr 1; funext σ; simp [star_mul']

theorem spinOpX_comm_spinFlip (N : ℕ) (x : Fin (N + 1)) :
    spinFlip N * spinOpX N x = spinOpX N x * spinFlip N := by
  rw [spinFlip, spinOpX_eq_monomial, monomialMat_mul, monomialMat_mul]
  congr 1; funext σ
  simp only [id_eq, flipAll, sBit_not]; ring

/-- `stripIso N` intertwines the physical spin operator `σ_{j+1}^z` on `(Fin N → Bool) → ℂ`
with `spinOpX N j.succ` on `H_{N+1}`. -/
theorem stripIso_intertwine_spinOpX (N : ℕ) (j : Fin N) (ψ : (Fin N → Bool) → ℂ) :
    stripIso N (fun η => sBit (η j) * ψ η) = (spinOpX N j.succ).mulVec (stripIso N ψ) := by
  ext σ
  rw [spinOpX_eq_monomial]
  simp only [Matrix.mulVec, dotProduct, monomialMat, Matrix.of_apply, id_eq]
  rw [Finset.sum_eq_single σ]
  · simp only [↓reduceIte, stripIso]
    cases h0 : σ ⟨0, Nat.zero_lt_succ N⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.tail, sBit_not]
      cases σ j.succ <;> simp [sBit]
    · simp only [↓reduceIte, Fin.tail]
      simp [sBit]
  · intro τ _ hτ; simp [hτ]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem matSx2_isSymm (N x : ℕ) : (matSx2 N x)ᵀ = matSx2 N x := by
  unfold matSx2; simp

theorem matSx2_sq (N x : ℕ) : matSx2 N x * matSx2 N x = 1 := by
  unfold matSx2
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; split_ifs <;> norm_num
  · simp [hab]

theorem matSx2_comm_kaufmanJ (N x : ℕ) :
    matSx2 N x * kaufmanJ N = kaufmanJ N * matSx2 N x := by
  unfold matSx2 kaufmanJ
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext a; ring

/-- **Exact Bogoliubov conjugation of Jordan–Wigner Majoranas by `σ_0^z σ_x^z`:**
For every `1 ≤ x ≤ N` and every `a : Fin (2 * (N + 1))`,
`spinOpX N x * jwGammaTilde N a * spinOpX N x = (matSx2 N x a a : ℂ) • jwGammaTilde N a`. -/
theorem spinOpX_conj_jwGammaTilde {N : ℕ} {x : Fin (N + 1)} (hx : 1 ≤ x.val)
    (a : Fin (2 * (N + 1))) :
    spinOpX N x * jwGammaTilde N a * spinOpX N x =
      (matSx2 N x.val a a : ℂ) • jwGammaTilde N a := by
  rw [spinOpX_eq_monomial, jwGammaTilde_eq_monomial, monomialMat_mul, monomialMat_mul,
    monomialMat_smul]
  congr 1
  funext σ
  simp only [id_eq, matSx2, Matrix.diagonal_apply_eq, Function.comp_apply]
  -- Compute `sBit (σ 0) * sBit (σ x) * sBit (f σ 0) * sBit (f σ x)` where `f = jwGammaFlip N a`
  have hsign : sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
      (sBit (jwGammaFlip N a σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (jwGammaFlip N a σ x)) =
      if a.val < 2 * x.val then (-1 : ℂ) else 1 := by
    unfold jwGammaFlip
    by_cases hev : a.val % 2 = 0
    · rw [if_pos hev]
      simp only [jwFlipIncl, Nat.zero_le, ↓reduceIte, sBit_not]
      by_cases hxa : x.val ≤ a.val / 2
      · rw [if_pos hxa, sBit_not, if_neg (by omega)]
        calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
              (-sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * -sBit (σ x))
            = (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
              (sBit (σ x) * sBit (σ x)) := by ring
          _ = 1 := by rw [sBit_mul_self, sBit_mul_self, mul_one]
      · rw [if_neg hxa, if_pos (by omega)]
        calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
              (-sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x))
            = -(sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
              (sBit (σ x) * sBit (σ x)) := by ring
          _ = -1 := by rw [sBit_mul_self, sBit_mul_self]; ring
    · rw [if_neg hev]
      by_cases hlt : a.val / 2 + 1 < N + 1
      · rw [dif_pos hlt]
        simp only [jwFlip, Nat.zero_lt_succ, ↓reduceIte, sBit_not]
        by_cases hxa : x.val < a.val / 2 + 1
        · rw [if_pos hxa, sBit_not, if_neg (by omega)]
          calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
                (-sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * -sBit (σ x))
              = (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
                (sBit (σ x) * sBit (σ x)) := by ring
            _ = 1 := by rw [sBit_mul_self, sBit_mul_self, mul_one]
        · rw [if_neg hxa, if_pos (by omega)]
          calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
                (-sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x))
              = -(sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
                (sBit (σ x) * sBit (σ x)) := by ring
            _ = -1 := by rw [sBit_mul_self, sBit_mul_self]; ring
      · rw [dif_neg hlt]
        have hxlt := x.isLt
        have hnot : ¬(a.val < 2 * x.val) := by omega
        rw [if_neg hnot]
        calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
              (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x))
            = (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) *
              (sBit (σ x) * sBit (σ x)) := by ring
          _ = 1 := by rw [sBit_mul_self, sBit_mul_self, mul_one]
  calc sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) * jwGammaCoeff N a σ *
        (sBit (jwGammaFlip N a σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (jwGammaFlip N a σ x))
      = (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ x) *
        (sBit (jwGammaFlip N a σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (jwGammaFlip N a σ x))) *
        jwGammaCoeff N a σ := by ring
    _ = (if a.val < 2 * x.val then (-1 : ℂ) else 1) * jwGammaCoeff N a σ := by rw [hsign]
    _ = ((if a.val < 2 * x.val then (-1 : ℝ) else 1 : ℝ) : ℂ) * jwGammaCoeff N a σ := by
        split_ifs <;> simp

/-! ### Section 2: Concrete `M₂` Eigenbasis, `A_x, B_x, S̃_x`, Rank-2 `[M₂, S_x]`, and Telescoping -/

/-- Inverse of `kaufmanM2 N β`, equal to `J M₂ J = S₂^{-1/2} S₁⁻¹ S₂^{-1/2}`. -/
noncomputable def kaufmanM2Inv (N : ℕ) (β : ℝ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  kaufmanJ N * kaufmanM2 N β * kaufmanJ N

theorem kaufmanM2Inv_mul (N : ℕ) (β : ℝ) :
    kaufmanM2Inv N β * kaufmanM2 N β = 1 :=
  kaufmanM2_J_inv N β

theorem kaufmanM2_mul_inv (N : ℕ) (β : ℝ) :
    kaufmanM2 N β * kaufmanM2Inv N β = 1 :=
  mul_eq_one_comm.mp (kaufmanM2_J_inv N β)

/-- `matSx2 N x` commutes with `kaufmanS2 N t` for EVERY `t : ℝ`, because `kaufmanS2` couples
only `(2j, 2j+1)` pairs and `2j < 2x ↔ 2j + 1 < 2x`. -/
theorem kaufmanS2_comm_matSx2 (N x : ℕ) (t : ℝ) :
    kaufmanS2 N t * matSx2 N x = matSx2 N x * kaufmanS2 N t := by
  ext a b
  simp only [matSx2, Matrix.mul_diagonal, Matrix.diagonal_mul, kaufmanS2, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; ring
  · rw [if_neg hab]
    by_cases hpair : (a.val % 2 = 0 ∧ b.val = a.val + 1) ∨ (b.val % 2 = 0 ∧ a.val = b.val + 1)
    · rw [if_pos hpair]
      have hsame : (a.val < 2 * x) ↔ (b.val < 2 * x) := by
        rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> omega
      by_cases h : a.val < 2 * x
      · rw [if_pos (hsame.mp h), if_pos h]; ring
      · rw [if_neg (mt hsame.mpr h), if_neg h]; ring
    · rw [if_neg hpair]; ring

/-- Standard basis vector on `Fin (2 * (N + 1))`. -/
def stdVec2 (N : ℕ) (k : Fin (2 * (N + 1))) : Fin (2 * (N + 1)) → ℝ :=
  fun i => if i = k then 1 else 0

/-- Exact rank-2 commutator `[kaufmanS1 N t, matSx2 N x]` on `Fin (2 * (N + 1))`. -/
theorem kaufmanS1_comm_matSx2 {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (t : ℝ) :
    kaufmanS1 N t * matSx2 N x - matSx2 N x * kaufmanS1 N t =
      (2 * Real.sinh (2 * t)) •
        (rankOne (stdVec2 N ⟨2 * x, by omega⟩) (stdVec2 N ⟨2 * x - 1, by omega⟩) -
         rankOne (stdVec2 N ⟨2 * x - 1, by omega⟩) (stdVec2 N ⟨2 * x, by omega⟩)) := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [Matrix.sub_apply, matSx2, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, rankOne, stdVec2, Matrix.of_apply, kaufmanS1]
  set idxA : Fin (2 * (N + 1)) := ⟨2 * x, by omega⟩
  set idxB : Fin (2 * (N + 1)) := ⟨2 * x - 1, by omega⟩
  have hAB : idxA ≠ idxB := fun h => by have := congrArg Fin.val h; dsimp [idxA, idxB] at this; omega
  have hltA : ¬(idxA.val < 2 * x) := by dsimp [idxA]; omega
  have hltB : idxB.val < 2 * x := by dsimp [idxB]; omega
  by_cases h1 : a = idxA ∧ b = idxB
  · rw [h1.1, h1.2]
    have hpair : (idxA.val % 2 = 1 ∧ idxB.val = idxA.val + 1 ∧ idxA.val < 2 * N + 1) ∨
        (idxB.val % 2 = 1 ∧ idxA.val = idxB.val + 1 ∧ idxB.val < 2 * N + 1) :=
      Or.inr ⟨by dsimp [idxB]; omega, by dsimp [idxA, idxB]; omega, by dsimp [idxB]; omega⟩
    rw [if_neg hAB, if_pos hpair, if_pos hltB, if_neg hltA,
      if_pos rfl, if_pos rfl, if_neg hAB, if_neg hAB.symm]
    ring
  · by_cases h2 : a = idxB ∧ b = idxA
    · rw [h2.1, h2.2]
      have hpair : (idxB.val % 2 = 1 ∧ idxA.val = idxB.val + 1 ∧ idxB.val < 2 * N + 1) ∨
          (idxA.val % 2 = 1 ∧ idxB.val = idxA.val + 1 ∧ idxA.val < 2 * N + 1) :=
        Or.inl ⟨by dsimp [idxB]; omega, by dsimp [idxA, idxB]; omega, by dsimp [idxB]; omega⟩
      rw [if_neg hAB.symm, if_pos hpair, if_neg hltA, if_pos hltB,
        if_neg hAB.symm, if_neg hAB, if_pos rfl, if_pos rfl]
      ring
    · have hrhs : (if a = idxA then (1 : ℝ) else 0) * (if b = idxB then 1 else 0) -
          (if a = idxB then 1 else 0) * (if b = idxA then 1 else 0) = 0 := by
        split_ifs <;> simp_all
      rw [hrhs, mul_zero]
      by_cases hab : a = b
      · rw [if_pos hab, hab]; ring
      · rw [if_neg hab]
        by_cases hpair : (a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
            (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1)
        · rw [if_pos hpair]
          have hsame : (a.val < 2 * x) ↔ (b.val < 2 * x) := by
            rcases hpair with ⟨ha1, hba, _⟩ | ⟨hb1, hab', _⟩
            · have hne : a.val ≠ 2 * x - 1 := by
                intro hEq; apply h2
                exact ⟨Fin.ext hEq, Fin.ext (by dsimp [idxA]; omega)⟩
              omega
            · have hne : b.val ≠ 2 * x - 1 := by
                intro hEq; apply h1
                exact ⟨Fin.ext (by dsimp [idxA]; omega), Fin.ext hEq⟩
              omega
          by_cases h : a.val < 2 * x
          · rw [if_pos (hsame.mp h), if_pos h]; ring
          · rw [if_neg (mt hsame.mpr h), if_neg h]; ring
        · rw [if_neg hpair]; ring

/-- Matrix conjugation of a rank-1 operator `S * |u⟩⟨v| * Sᵀ = |S u⟩⟨S v|`. -/
private theorem mat_mul_rankOne_mul_symm {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) (u v : n → ℝ) :
    S * rankOne u v * S = rankOne (S.mulVec u) (S.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.mulVec, dotProduct]
  calc ∑ k : n, (∑ l : n, S i l * (u l * v k)) * S k j
      = ∑ k : n, (∑ l : n, S i l * u l) * (S j k * v k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hSjk : S k j = S j k := by
          have := congrFun (congrFun hS j) k; simpa [Matrix.transpose_apply] using this
        rw [hSjk, Finset.sum_mul]
        have hpull : ∑ l : n, S i l * (u l * v k) * S j k =
            (∑ l : n, S i l * u l) * (S j k * v k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [← hpull]
    _ = (∑ l : n, S i l * u l) * (∑ k : n, S j k * v k) := by
        rw [Finset.mul_sum]

/-- **Lemma 2.5(ii) eq. `(str:Mcomm)`, concrete `[M₂, 𝒮_x]`:**
For every `1 ≤ x ≤ N` and `β : ℝ`,
`[kaufmanM2 N β, matSx2 N x] = 2 sinh(2 β^*) * (|a_x^{(2)}⟩⟨a_x^{(1)}| - |a_x^{(1)}⟩⟨a_x^{(2)}|)`
where `a_x^{(1)} = S₂^{1/2} e_{2x-1}` and `a_x^{(2)} = S₂^{1/2} e_{2x}`. -/
theorem kaufmanM2_comm_matSx2 {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (β : ℝ) :
    let a1 := (kaufmanS2 N (β / 2)).mulVec (stdVec2 N ⟨2 * x - 1, by omega⟩)
    let a2 := (kaufmanS2 N (β / 2)).mulVec (stdVec2 N ⟨2 * x, by omega⟩)
    kaufmanM2 N β * matSx2 N x - matSx2 N x * kaufmanM2 N β =
      (2 * Real.sinh (2 * betaStar β)) • (rankOne a2 a1 - rankOne a1 a2) := by
  intro a1 a2
  have hS2symm : (kaufmanS2 N (β / 2))ᵀ = kaufmanS2 N (β / 2) := kaufmanS2_isSymm N (β / 2)
  have hcomm := kaufmanS2_comm_matSx2 N x (β / 2)
  have hS1 := kaufmanS1_comm_matSx2 hx1 hxN (betaStar β)
  calc kaufmanM2 N β * matSx2 N x - matSx2 N x * kaufmanM2 N β
      = kaufmanS2 N (β / 2) * (kaufmanS1 N (betaStar β) * matSx2 N x -
          matSx2 N x * kaufmanS1 N (betaStar β)) * kaufmanS2 N (β / 2) := by
        unfold kaufmanM2
        have h1 : kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2) * matSx2 N x =
            kaufmanS2 N (β / 2) * (kaufmanS1 N (betaStar β) * matSx2 N x) * kaufmanS2 N (β / 2) := by
          calc kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2) * matSx2 N x
              = kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * (kaufmanS2 N (β / 2) * matSx2 N x) := by
                simp [Matrix.mul_assoc]
            _ = kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * (matSx2 N x * kaufmanS2 N (β / 2)) := by
                rw [hcomm]
            _ = kaufmanS2 N (β / 2) * (kaufmanS1 N (betaStar β) * matSx2 N x) * kaufmanS2 N (β / 2) := by
                simp [Matrix.mul_assoc]
        have h2 : matSx2 N x * (kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2)) =
            kaufmanS2 N (β / 2) * (matSx2 N x * kaufmanS1 N (betaStar β)) * kaufmanS2 N (β / 2) := by
          calc matSx2 N x * (kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2))
              = (matSx2 N x * kaufmanS2 N (β / 2)) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2) := by
                simp [Matrix.mul_assoc]
            _ = (kaufmanS2 N (β / 2) * matSx2 N x) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2) := by
                rw [← hcomm]
            _ = kaufmanS2 N (β / 2) * (matSx2 N x * kaufmanS1 N (betaStar β)) * kaufmanS2 N (β / 2) := by
                simp [Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    _ = (2 * Real.sinh (2 * betaStar β)) •
          (kaufmanS2 N (β / 2) * rankOne (stdVec2 N ⟨2 * x, by omega⟩) (stdVec2 N ⟨2 * x - 1, by omega⟩) *
            kaufmanS2 N (β / 2) -
           kaufmanS2 N (β / 2) * rankOne (stdVec2 N ⟨2 * x - 1, by omega⟩) (stdVec2 N ⟨2 * x, by omega⟩) *
            kaufmanS2 N (β / 2)) := by
        rw [hS1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    _ = (2 * Real.sinh (2 * betaStar β)) • (rankOne a2 a1 - rankOne a1 a2) := by
        rw [mat_mul_rankOne_mul_symm _ hS2symm, mat_mul_rankOne_mul_symm _ hS2symm]

/-- **Lemma 2.5(ii) eq. `(str:Mcomm)`, concrete `[𝒮_x, M₂⁻¹]`:**
`[matSx2 N x, kaufmanM2Inv N β] = 2 sinh(2 β^*) * (|ã_x^{(2)}⟩⟨ã_x^{(1)}| - |ã_x^{(1)}⟩⟨ã_x^{(2)}|)`
where `ã_x^{(1)} = S₂^{-1/2} e_{2x-1}` and `ã_x^{(2)} = S₂^{-1/2} e_{2x}`. -/
theorem matSx2_comm_kaufmanM2Inv {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (β : ℝ) :
    let ta1 := (kaufmanS2 N (-(β / 2))).mulVec (stdVec2 N ⟨2 * x - 1, by omega⟩)
    let ta2 := (kaufmanS2 N (-(β / 2))).mulVec (stdVec2 N ⟨2 * x, by omega⟩)
    matSx2 N x * kaufmanM2Inv N β - kaufmanM2Inv N β * matSx2 N x =
      (2 * Real.sinh (2 * betaStar β)) • (rankOne ta2 ta1 - rankOne ta1 ta2) := by
  intro ta1 ta2
  have hJMJ : kaufmanM2Inv N β =
      kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) := by
    unfold kaufmanM2Inv kaufmanM2
    calc kaufmanJ N * (kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2)) * kaufmanJ N
        = (kaufmanJ N * kaufmanS2 N (β / 2) * kaufmanJ N) *
          (kaufmanJ N * kaufmanS1 N (betaStar β) * kaufmanJ N) *
          (kaufmanJ N * kaufmanS2 N (β / 2) * kaufmanJ N) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (kaufmanJ N) (kaufmanJ N), kaufmanJ_sq, Matrix.one_mul,
              ← Matrix.mul_assoc (kaufmanJ N) (kaufmanJ N), kaufmanJ_sq, Matrix.one_mul]
      _ = _ := by rw [kaufmanJ_S2_J, kaufmanJ_S1_J]
  have hS2symm : (kaufmanS2 N (-(β / 2)))ᵀ = kaufmanS2 N (-(β / 2)) := kaufmanS2_isSymm N (-(β / 2))
  have hcomm := kaufmanS2_comm_matSx2 N x (-(β / 2))
  have hS1 := kaufmanS1_comm_matSx2 hx1 hxN (-betaStar β)
  have hS1_neg : matSx2 N x * kaufmanS1 N (-betaStar β) - kaufmanS1 N (-betaStar β) * matSx2 N x =
      (2 * Real.sinh (2 * betaStar β)) •
        (rankOne (stdVec2 N ⟨2 * x, by omega⟩) (stdVec2 N ⟨2 * x - 1, by omega⟩) -
         rankOne (stdVec2 N ⟨2 * x - 1, by omega⟩) (stdVec2 N ⟨2 * x, by omega⟩)) := by
    have hneg : matSx2 N x * kaufmanS1 N (-betaStar β) - kaufmanS1 N (-betaStar β) * matSx2 N x =
        -(kaufmanS1 N (-betaStar β) * matSx2 N x - matSx2 N x * kaufmanS1 N (-betaStar β)) := by abel
    rw [hneg, hS1, ← neg_smul, mul_neg, Real.sinh_neg]; congr 1; ring
  rw [hJMJ]
  calc matSx2 N x * (kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2))) -
        (kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2))) * matSx2 N x
      = kaufmanS2 N (-(β / 2)) *
          (matSx2 N x * kaufmanS1 N (-betaStar β) - kaufmanS1 N (-betaStar β) * matSx2 N x) *
          kaufmanS2 N (-(β / 2)) := by
        have h1 : matSx2 N x * (kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2))) =
            kaufmanS2 N (-(β / 2)) * (matSx2 N x * kaufmanS1 N (-betaStar β)) * kaufmanS2 N (-(β / 2)) := by
          calc matSx2 N x * (kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)))
              = (matSx2 N x * kaufmanS2 N (-(β / 2))) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) := by
                simp [Matrix.mul_assoc]
            _ = (kaufmanS2 N (-(β / 2)) * matSx2 N x) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) := by
                rw [← hcomm]
            _ = kaufmanS2 N (-(β / 2)) * (matSx2 N x * kaufmanS1 N (-betaStar β)) * kaufmanS2 N (-(β / 2)) := by
                simp [Matrix.mul_assoc]
        have h2 : kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) * matSx2 N x =
            kaufmanS2 N (-(β / 2)) * (kaufmanS1 N (-betaStar β) * matSx2 N x) * kaufmanS2 N (-(β / 2)) := by
          calc kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) * matSx2 N x
              = kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * (kaufmanS2 N (-(β / 2)) * matSx2 N x) := by
                simp [Matrix.mul_assoc]
            _ = kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * (matSx2 N x * kaufmanS2 N (-(β / 2))) := by
                rw [hcomm]
            _ = kaufmanS2 N (-(β / 2)) * (kaufmanS1 N (-betaStar β) * matSx2 N x) * kaufmanS2 N (-(β / 2)) := by
                simp [Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    _ = (2 * Real.sinh (2 * betaStar β)) •
          (kaufmanS2 N (-(β / 2)) * rankOne (stdVec2 N ⟨2 * x, by omega⟩) (stdVec2 N ⟨2 * x - 1, by omega⟩) *
            kaufmanS2 N (-(β / 2)) -
           kaufmanS2 N (-(β / 2)) * rankOne (stdVec2 N ⟨2 * x - 1, by omega⟩) (stdVec2 N ⟨2 * x, by omega⟩) *
            kaufmanS2 N (-(β / 2))) := by
        rw [hS1_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    _ = (2 * Real.sinh (2 * betaStar β)) • (rankOne ta2 ta1 - rankOne ta1 ta2) := by
        rw [mat_mul_rankOne_mul_symm _ hS2symm, mat_mul_rankOne_mul_symm _ hS2symm]

/-- **Parseval / operator-norm bound for `kaufmanS2 N t` (eq. `str:parseval`):**
For every `t : ℝ` and `v : Fin (2 * (N + 1)) → ℝ`,
`∑ a, ((kaufmanS2 N t).mulVec v a)^2 ≤ Real.exp (4 * |t|) * ∑ a, v a ^ 2`.
In particular, at `t = ±β/2` (`β > 0`), `∑_{x=1}^N (a_x^{(α)} ⬝ᵥ v)^2 ≤ exp(2 β) * ∑ a, v a ^ 2`. -/
theorem kaufmanS2_l2_le (N : ℕ) (t : ℝ) (v : Fin (2 * (N + 1)) → ℝ) :
    (∑ a : Fin (2 * (N + 1)), ((kaufmanS2 N t).mulVec v a) ^ 2) ≤
      Real.exp (4 * |t|) * ∑ a : Fin (2 * (N + 1)), v a ^ 2 := by
  let e : Fin (N + 1) ⊕ Fin (N + 1) ≃ Fin (2 * (N + 1)) :=
    { toFun := Sum.elim (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
      invFun := fun a => if a.val % 2 = 0 then Sum.inl ⟨a.val / 2, by omega⟩
        else Sum.inr ⟨a.val / 2, by omega⟩
      left_inv := fun s => by cases s with
        | inl j => simp
        | inr j => simp [show (2 * j.val + 1) / 2 = j.val by omega]
      right_inv := fun a => by
        by_cases ha : a.val % 2 = 0
        · simp [ha]; exact Fin.ext (by dsimp; omega)
        · simp [ha]; exact Fin.ext (by dsimp; omega) }
  -- Compute `(S₂ v)_{2j}` and `(S₂ v)_{2j+1}` directly
  have hS2_even : ∀ j : Fin (N + 1),
      (kaufmanS2 N t).mulVec v ⟨2 * j.val, by omega⟩ =
        Real.cosh (2 * t) * v ⟨2 * j.val, by omega⟩ + Real.sinh (2 * t) * v ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin (N + 1), kaufmanS2 N t ⟨2 * j.val, by omega⟩ (e (Sum.inl i)) * v (e (Sum.inl i)) =
        Real.cosh (2 * t) * v ⟨2 * j.val, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, kaufmanS2, Matrix.of_apply]
        rw [if_pos rfl]
      · intro i _ hij
        have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * i.val, by omega⟩ :=
          fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        have hnp : ¬((2 * j.val) % 2 = 0 ∧ 2 * i.val = 2 * j.val + 1 ∨
            (2 * i.val) % 2 = 0 ∧ 2 * j.val = 2 * i.val + 1) := by omega
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_neg hnp, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ i : Fin (N + 1), kaufmanS2 N t ⟨2 * j.val, by omega⟩ (e (Sum.inr i)) * v (e (Sum.inr i)) =
        Real.sinh (2 * t) * v ⟨2 * j.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this
        have hp : (2 * j.val) % 2 = 0 ∧ 2 * j.val + 1 = 2 * j.val + 1 ∨
            (2 * j.val + 1) % 2 = 0 ∧ 2 * j.val = 2 * j.val + 1 + 1 := Or.inl ⟨by omega, rfl⟩
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inr, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_pos hp]
      · intro i _ hij
        have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * i.val + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this; omega
        have hnp : ¬((2 * j.val) % 2 = 0 ∧ 2 * i.val + 1 = 2 * j.val + 1 ∨
            (2 * i.val + 1) % 2 = 0 ∧ 2 * j.val = 2 * i.val + 1 + 1) := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inr, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_neg hnp, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
  have hS2_odd : ∀ j : Fin (N + 1),
      (kaufmanS2 N t).mulVec v ⟨2 * j.val + 1, by omega⟩ =
        Real.sinh (2 * t) * v ⟨2 * j.val, by omega⟩ + Real.cosh (2 * t) * v ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin (N + 1), kaufmanS2 N t ⟨2 * j.val + 1, by omega⟩ (e (Sum.inl i)) * v (e (Sum.inl i)) =
        Real.sinh (2 * t) * v ⟨2 * j.val, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this
        have hp : (2 * j.val + 1) % 2 = 0 ∧ 2 * j.val = 2 * j.val + 1 + 1 ∨
            (2 * j.val) % 2 = 0 ∧ 2 * j.val + 1 = 2 * j.val + 1 := Or.inr ⟨by omega, rfl⟩
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_pos hp]
      · intro i _ hij
        have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * i.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this; omega
        have hnp : ¬((2 * j.val + 1) % 2 = 0 ∧ 2 * i.val = 2 * j.val + 1 + 1 ∨
            (2 * i.val) % 2 = 0 ∧ 2 * j.val + 1 = 2 * i.val + 1) := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_neg hnp, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ i : Fin (N + 1), kaufmanS2 N t ⟨2 * j.val + 1, by omega⟩ (e (Sum.inr i)) * v (e (Sum.inr i)) =
        Real.cosh (2 * t) * v ⟨2 * j.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inr, kaufmanS2, Matrix.of_apply]
        rw [if_pos rfl]
      · intro i _ hij
        have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * i.val + 1, by omega⟩ :=
          fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        have hnp : ¬((2 * j.val + 1) % 2 = 0 ∧ 2 * i.val + 1 = 2 * j.val + 1 + 1 ∨
            (2 * i.val + 1) % 2 = 0 ∧ 2 * j.val + 1 = 2 * i.val + 1 + 1) := by omega
        dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inr, kaufmanS2, Matrix.of_apply]
        rw [if_neg hne, if_neg hnp, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
  -- Pair-by-pair `2 × 2` bound: `(ch x + sh y)^2 + (sh x + ch y)^2 ≤ e^{4|t|} (x^2 + y^2)`
  have h2x2 : ∀ x y : ℝ,
      (Real.cosh (2 * t) * x + Real.sinh (2 * t) * y) ^ 2 +
      (Real.sinh (2 * t) * x + Real.cosh (2 * t) * y) ^ 2 ≤
      Real.exp (4 * |t|) * (x ^ 2 + y ^ 2) := by
    intro x y
    have hch : Real.cosh (2 * t) = (Real.exp (2 * |t|) + Real.exp (-(2 * |t|))) / 2 := by
      rw [show Real.cosh (2 * t) = Real.cosh (2 * |t|) by
        rcases le_or_gt 0 t with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_neg ht, mul_neg, Real.cosh_neg]]
      exact Real.cosh_eq _
    have hsh_abs : |Real.sinh (2 * t)| = (Real.exp (2 * |t|) - Real.exp (-(2 * |t|))) / 2 := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)), Real.sinh_eq]
      · rw [abs_of_neg ht]
        have hneg : Real.sinh (2 * t) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
        rw [abs_of_nonpos hneg, ← Real.sinh_neg, show -(2 * t) = 2 * -t by ring, Real.sinh_eq]
    have hsum_sq : (Real.cosh (2 * t) + |Real.sinh (2 * t)|) ^ 2 = Real.exp (4 * |t|) := by
      rw [hch, hsh_abs]
      have hadd : (Real.exp (2 * |t|) + Real.exp (-(2 * |t|))) / 2 +
          (Real.exp (2 * |t|) - Real.exp (-(2 * |t|))) / 2 = Real.exp (2 * |t|) := by ring
      rw [hadd, sq, ← Real.exp_add]; congr 1; ring
    have hexp : (Real.cosh (2 * t) * x + Real.sinh (2 * t) * y) ^ 2 +
        (Real.sinh (2 * t) * x + Real.cosh (2 * t) * y) ^ 2 =
        (Real.cosh (2 * t) ^ 2 + Real.sinh (2 * t) ^ 2) * (x ^ 2 + y ^ 2) +
        4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y) := by ring
    have hxy : 4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y) ≤
        2 * Real.cosh (2 * t) * |Real.sinh (2 * t)| * (x ^ 2 + y ^ 2) := by
      have h1 : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
      have h2 : 4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y) ≤
          |4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y)| := le_abs_self _
      have h3 : |4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y)| =
          2 * Real.cosh (2 * t) * |Real.sinh (2 * t)| * |2 * x * y| := by
        have hch_pos : 0 < Real.cosh (2 * t) := Real.cosh_pos _
        calc |4 * Real.cosh (2 * t) * Real.sinh (2 * t) * (x * y)|
            = |((2 * Real.cosh (2 * t)) * Real.sinh (2 * t)) * (2 * x * y)| := by congr 1; ring
          _ = |(2 * Real.cosh (2 * t)) * Real.sinh (2 * t)| * |2 * x * y| := abs_mul _ _
          _ = |2 * Real.cosh (2 * t)| * |Real.sinh (2 * t)| * |2 * x * y| := by rw [abs_mul]
          _ = 2 * Real.cosh (2 * t) * |Real.sinh (2 * t)| * |2 * x * y| := by
              rw [abs_of_pos (by positivity)]
      rw [h3] at h2
      have hc : 0 ≤ 2 * Real.cosh (2 * t) * |Real.sinh (2 * t)| := by
        have := Real.cosh_pos (2 * t); positivity
      exact h2.trans (mul_le_mul_of_nonneg_left h1 hc)
    rw [hexp, ← hsum_sq]
    have hsq_eq : (Real.cosh (2 * t) + |Real.sinh (2 * t)|) ^ 2 =
        Real.cosh (2 * t) ^ 2 + Real.sinh (2 * t) ^ 2 + 2 * Real.cosh (2 * t) * |Real.sinh (2 * t)| := by
      rw [add_sq, sq_abs]; ring
    rw [hsq_eq]
    nlinarith
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Equiv.sum_comp e, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  rw [hS2_even j, hS2_odd j]
  exact h2x2 _ _

/-- **Parseval bound (eq. `str:parseval`):**
For `β > 0`, `s ∈ {1, -1}`, and every `v : Fin (2 * (N + 1)) → ℝ`,
both `∑_{x=1}^N ((S₂^{s β/2} e_{2x-1}) ⬝ᵥ v)^2` and `∑_{x=1}^N ((S₂^{s β/2} e_{2x}) ⬝ᵥ v)^2`
are bounded by `exp(2 β) * ∑_a v_a^2`. -/
theorem parseval_kaufmanS2 {N : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ) (ht : |t| = β / 2)
    (v : Fin (2 * (N + 1)) → ℝ) :
    (∑ x : Fin N, dotProduct ((kaufmanS2 N t).mulVec (stdVec2 N ⟨2 * (x.val + 1) - 1, by omega⟩)) v ^ 2 ≤
      Real.exp (2 * β) * ∑ a : Fin (2 * (N + 1)), v a ^ 2) ∧
    (∑ x : Fin N, dotProduct ((kaufmanS2 N t).mulVec (stdVec2 N ⟨2 * (x.val + 1), by omega⟩)) v ^ 2 ≤
      Real.exp (2 * β) * ∑ a : Fin (2 * (N + 1)), v a ^ 2) := by
  have hS2symm : (kaufmanS2 N t)ᵀ = kaufmanS2 N t := kaufmanS2_isSymm N t
  have hdot : ∀ k : Fin (2 * (N + 1)),
      dotProduct ((kaufmanS2 N t).mulVec (stdVec2 N k)) v = (kaufmanS2 N t).mulVec v k := fun k => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS2symm]
    simp only [dotProduct, stdVec2]
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h4t : 4 * |t| = 2 * β := by rw [ht]; ring
  have hbound := kaufmanS2_l2_le N t v
  rw [h4t] at hbound
  constructor
  · simp_rw [hdot]
    let f : Fin N ↪ Fin (2 * (N + 1)) :=
      ⟨fun x => ⟨2 * (x.val + 1) - 1, by omega⟩, fun x y h => by
        have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)⟩
    have hmap : ∑ x : Fin N, ((kaufmanS2 N t).mulVec v ⟨2 * (x.val + 1) - 1, by omega⟩) ^ 2 =
        ∑ a ∈ Finset.univ.map f, ((kaufmanS2 N t).mulVec v a) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans hbound
  · simp_rw [hdot]
    let f : Fin N ↪ Fin (2 * (N + 1)) :=
      ⟨fun x => ⟨2 * (x.val + 1), by omega⟩, fun x y h => by
        have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)⟩
    have hmap : ∑ x : Fin N, ((kaufmanS2 N t).mulVec v ⟨2 * (x.val + 1), by omega⟩) ^ 2 =
        ∑ a ∈ Finset.univ.map f, ((kaufmanS2 N t).mulVec v a) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans hbound

/-! ### Concrete `M₂` Eigenbasis & Reflection Matrices `reflA, reflB, reflStilde` -/

/-- Single-fermion energy `γ(k)` for a Robin momentum `k ∈ (0, π)` at `β > β_c`. -/
noncomputable def modeGamma (β k : ℝ) : ℝ :=
  invCosh (Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k / 2) ^ 2)

/-- Even-subspace embedding `u_m ∈ ℝ^{2(N+1)}` of a Robin eigenmode `w_m ∈ ℝ^{N+1}`. -/
noncomputable def modeUVec {N : ℕ} (w : Fin (N + 1) → ℝ) : Fin (2 * (N + 1)) → ℝ :=
  fun a => if a.val % 2 = 0 then (1 / Real.sqrt 2) * w ⟨a.val / 2, by omega⟩ else 0

/-- Odd-subspace partner `v_m = (1 / sinh γ_m) A₂ u_m` where `A₂ = (1/2)(M₂ - J M₂ J)`. -/
noncomputable def modeVVec (N : ℕ) (β k : ℝ) (w : Fin (N + 1) → ℝ) : Fin (2 * (N + 1)) → ℝ :=
  (1 / Real.sinh (modeGamma β k)) •
    (((1 / 2 : ℝ) • (kaufmanM2 N β - kaufmanM2Inv N β)).mulVec (modeUVec w))

/-- Positive-energy `M₂`-eigenvector `e_m^+ = u_m + v_m` (eigenvalue `exp(γ_m)`). -/
noncomputable def modeEPlus (N : ℕ) (β k : ℝ) (w : Fin (N + 1) → ℝ) : Fin (2 * (N + 1)) → ℝ :=
  modeUVec w + modeVVec N β k w

/-- Negative-energy `M₂`-eigenvector `e_m^- = u_m - v_m = J e_m^+` (eigenvalue `exp(-γ_m)`). -/
noncomputable def modeEMinus (N : ℕ) (β k : ℝ) (w : Fin (N + 1) → ℝ) : Fin (2 * (N + 1)) → ℝ :=
  modeUVec w - modeVVec N β k w

/-- Concrete `(N+1) × (N+1)` reflection matrix `(𝒜_x)_{mn} = ⟨e_m^+, 𝒮_x e_n^+⟩`. -/
noncomputable def reflA (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ)
    (x : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n =>
    dotProduct (modeEPlus N β (k m) (w m)) ((matSx2 N x).mulVec (modeEPlus N β (k n) (w n)))

/-- Concrete `(N+1) × (N+1)` reflection matrix `(ℬ_x)_{mn} = ⟨e_m^+, 𝒮_x e_n^-⟩`. -/
noncomputable def reflB (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ)
    (x : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n =>
    dotProduct (modeEPlus N β (k m) (w m)) ((matSx2 N x).mulVec (modeEMinus N β (k n) (w n)))

/-- Concrete `(N+1) × (N+1)` position-basis reflection `(S̃_x)_{mn} = ⟨w_m, sgn_x w_n⟩`. -/
noncomputable def reflStilde (N : ℕ) (w : Fin (N + 1) → Fin (N + 1) → ℝ) (x : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n => dotProduct (w m) ((sgnMat N x).mulVec (w n))

/-- Diagonal single-fermion decay matrix `B₁ = diag(exp(-γ_m))`. -/
noncomputable def matB1 (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun m => Real.exp (-modeGamma β (k m))

/-- Inverse `B₁⁻¹ = diag(exp(γ_m))`. -/
noncomputable def matB1Inv (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun m => Real.exp (modeGamma β (k m))

/-- **Concrete `M₂` eigenbasis properties & exact Lemma 2.5(ii) reflection identities**
for ANY `N ≥ 1`, `β > β_c`, and orthonormal Robin eigenbasis `(k, w)`. -/
theorem concrete_kaufman_basis_and_reflection {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hw_eig : ∀ m : Fin (N + 1),
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0) :
    let eP := fun m => modeEPlus N β (k m) (w m)
    let eM := fun m => modeEMinus N β (k m) (w m)
    -- 1. Single-fermion energies and `M₂` eigenvalues
    (∀ m, 2 * (β - betaStar β) < modeGamma β (k m) ∧
      Real.cosh (modeGamma β (k m)) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2) ∧
    (∀ m, (kaufmanM2 N β).mulVec (eP m) = Real.exp (modeGamma β (k m)) • eP m) ∧
    (∀ m, (kaufmanM2 N β).mulVec (eM m) = Real.exp (-modeGamma β (k m)) • eM m) ∧
    (∀ m, (kaufmanJ N).mulVec (eP m) = eM m) ∧
    -- 2. Orthonormality & completeness in `ℝ^{2(N+1)}`
    (∀ m n, dotProduct (eP m) (eP n) = if m = n then 1 else 0) ∧
    (∀ m n, dotProduct (eM m) (eM n) = if m = n then 1 else 0) ∧
    (∀ m n, dotProduct (eP m) (eM n) = 0) ∧
    (∀ v : Fin (2 * (N + 1)) → ℝ,
      v = (∑ m : Fin (N + 1), dotProduct (eP m) v • eP m) +
          (∑ m : Fin (N + 1), dotProduct (eM m) v • eM m)) ∧
    -- 3. Exact reflection matrix identities for EVERY `x : ℕ`
    (∀ x : ℕ,
      let A := reflA N β k w x
      let B := reflB N β k w x
      let S := reflStilde N w x
      Aᵀ = A ∧ Bᵀ = B ∧ Sᵀ = S ∧ S * S = 1 ∧
      A + B = S ∧ A * A + B * B = 1 ∧ A * B + B * A = 0) := by
  intro eP eM
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have hβstar_lt : betaStar β < β := betaStar_lt_of_gt_betaC hβ
  set C := Real.cosh (2 * β)
  set c := Real.cosh (2 * betaStar β)
  set ρ0 := (C + 1) * (c - 1)
  set ρN := (C - 1) * (c - 1)
  have hcosh_arg_gt1 : ∀ m : Fin (N + 1),
      1 < Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2 := fun m => by
    have h1 : 1 ≤ Real.cosh (2 * (β - betaStar β)) := Real.one_le_cosh _
    have hsin : 0 < Real.sin (k m / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk m).1]) (by linarith [(hk m).2, Real.pi_pos])
    nlinarith [sq_pos_of_pos hsin]
  have hγ_cosh : ∀ m : Fin (N + 1),
      Real.cosh (modeGamma β (k m)) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2 := fun m =>
    cosh_invCosh (hcosh_arg_gt1 m).le
  have hγ_pos : ∀ m : Fin (N + 1), 0 < modeGamma β (k m) := fun m => invCosh_pos (hcosh_arg_gt1 m)
  have hγ_gt_gap : ∀ m : Fin (N + 1), 2 * (β - betaStar β) < modeGamma β (k m) := fun m =>
    gamma_gt_of_cosh_eq (hγ_pos m).le (by linarith) (hk m).1 (hk m).2 (hγ_cosh m)
  set M₂ := kaufmanM2 N β
  set J := kaufmanJ N
  set K₂ : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ := (1 / 2 : ℝ) • (M₂ + kaufmanM2Inv N β)
  set A₂ : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ := (1 / 2 : ℝ) • (M₂ - kaufmanM2Inv N β)
  have hJMJ_M2 : kaufmanM2Inv N β * M₂ = 1 := kaufmanM2Inv_mul N β
  have hM2_JMJ : M₂ * kaufmanM2Inv N β = 1 := kaufmanM2_mul_inv N β
  have hM2_symm : M₂ᵀ = M₂ := kaufmanM2_isSymm N β
  have hJ_symm : Jᵀ = J := by unfold J kaufmanJ; simp
  have hJMJ_symm : (kaufmanM2Inv N β)ᵀ = kaufmanM2Inv N β := by
    unfold kaufmanM2Inv
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ_symm, hM2_symm, Matrix.mul_assoc]
  have hA2_symm : A₂ᵀ = A₂ := by
    dsimp only [A₂]; rw [Matrix.transpose_smul, Matrix.transpose_sub, hM2_symm, hJMJ_symm]
  have hM2_eq : M₂ = K₂ + A₂ := by
    ext a b; simp only [K₂, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hJMJ_eq : kaufmanM2Inv N β = K₂ - A₂ := by
    ext a b; simp only [K₂, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hKA_comm : K₂ * A₂ = A₂ * K₂ := by
    dsimp only [K₂, A₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hM2_JMJ, hJMJ_M2]
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hA2_sq : A₂ * A₂ = K₂ * K₂ - 1 := by
    have h1 : (K₂ + A₂) * (K₂ - A₂) = 1 := by rw [← hM2_eq, ← hJMJ_eq, hM2_JMJ]
    have h2 : (K₂ + A₂) * (K₂ - A₂) = K₂ * K₂ - A₂ * A₂ := by
      simp only [Matrix.add_mul, Matrix.mul_sub, hKA_comm]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [h2] at h1
    ext a b
    have hab := congrFun (congrFun h1 a) b
    simp only [Matrix.sub_apply] at hab ⊢; linarith
  have hK2_parity : ∀ a b : Fin (2 * (N + 1)), a.val % 2 ≠ b.val % 2 → K₂ a b = 0 := by
    intro a b hne
    dsimp only [K₂, kaufmanM2Inv, kaufmanJ]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    split_ifs <;> (first | omega | ring)
  have hA2_parity : ∀ a b : Fin (2 * (N + 1)), a.val % 2 = b.val % 2 → A₂ a b = 0 := by
    intro a b heq
    dsimp only [A₂, kaufmanM2Inv, kaufmanJ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    split_ifs <;> (first | omega | ring)
  have hK2_even : ∀ i j : Fin (N + 1),
      K₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
        Real.cosh (2 * (β - betaStar β)) * (if i = j then 1 else 0) +
        robinLaplacian N (1 - ρ0) (1 - ρN) i j := by
    intro i j
    have hev : K₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
        M₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ := by
      dsimp only [K₂, kaufmanM2Inv, kaufmanJ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        smul_eq_mul, show (2 * i.val) % 2 = 0 by omega, show (2 * j.val) % 2 = 0 by omega, ↓reduceIte]
      ring
    rw [hev]; exact kaufmanM2_even_block_eq_robinLaplacian hN hβ0 i j
  let splitEquiv : Fin (N + 1) ⊕ Fin (N + 1) ≃ Fin (2 * (N + 1)) :=
    { toFun := Sum.elim (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
      invFun := fun x => if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
        else Sum.inr ⟨x.val / 2, by omega⟩
      left_inv := fun s => by cases s with
        | inl j => simp
        | inr j => simp [show (2 * j.val + 1) % 2 ≠ 0 by omega, show (2 * j.val + 1) / 2 = j.val by omega]
      right_inv := fun x => by
        by_cases hx : x.val % 2 = 0
        · simp [hx]; exact Fin.ext (by dsimp; omega)
        · simp [hx]; exact Fin.ext (by dsimp; omega) }
  have hu_eig : ∀ m : Fin (N + 1),
      K₂.mulVec (modeUVec (w m)) = Real.cosh (modeGamma β (k m)) • modeUVec (w m) := by
    intro m; ext a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a.val % 2 = 0
    · rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
      have hodd_zero : ∑ j : Fin (N + 1),
          K₂ a (splitEquiv (Sum.inr j)) * modeUVec (w m) (splitEquiv (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [splitEquiv, modeUVec, show (2 * j.val + 1) % 2 ≠ 0 by omega]
      rw [hodd_zero, add_zero]
      set i0 : Fin (N + 1) := ⟨a.val / 2, by omega⟩
      have ha_eq : a = ⟨2 * i0.val, by omega⟩ := Fin.ext (by dsimp only [i0]; omega)
      rw [ha_eq]
      have hev_sum : ∑ j : Fin (N + 1),
          K₂ ⟨2 * i0.val, by omega⟩ (splitEquiv (Sum.inl j)) * modeUVec (w m) (splitEquiv (Sum.inl j)) =
          (1 / Real.sqrt 2) * (Real.cosh (2 * (β - betaStar β)) * w m i0 +
            ∑ j : Fin (N + 1), robinLaplacian N (1 - ρ0) (1 - ρN) i0 j * w m j) := by
        have hstep : ∀ j : Fin (N + 1),
            K₂ ⟨2 * i0.val, by omega⟩ (splitEquiv (Sum.inl j)) * modeUVec (w m) (splitEquiv (Sum.inl j)) =
            (1 / Real.sqrt 2) * (Real.cosh (2 * (β - betaStar β)) * (if i0 = j then 1 else 0) * w m j) +
            (1 / Real.sqrt 2) * (robinLaplacian N (1 - ρ0) (1 - ρN) i0 j * w m j) := fun j => by
          simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, modeUVec,
            show (2 * j.val) % 2 = 0 by omega, ↓reduceIte, show (2 * j.val) / 2 = j.val by omega, Fin.eta]
          rw [hK2_even i0 j]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [← mul_add]; congr 1
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hL_row := congrFun (hw_eig m) i0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hL_row
      rw [hev_sum, hL_row, hγ_cosh m]
      simp only [modeUVec, show (2 * i0.val) % 2 = 0 by omega, ↓reduceIte,
        show (2 * i0.val) / 2 = i0.val by omega, Fin.eta]
      ring
    · have hu0 : modeUVec (w m) a = 0 := by simp [modeUVec, ha]
      rw [hu0, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val % 2 = 0
      · rw [hK2_parity a b (by omega), zero_mul]
      · simp [modeUVec, hb]
  have hv_odd : ∀ m a, a.val % 2 = 0 → modeVVec N β (k m) (w m) a = 0 := fun m a ha => by
    simp only [modeVVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have h0 : ∑ b : Fin (2 * (N + 1)), A₂ a b * modeUVec (w m) b = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val % 2 = 0
      · rw [hA2_parity a b (by omega), zero_mul]
      · simp [modeUVec, hb]
    change (1 / Real.sinh (modeGamma β (k m))) * (∑ b, A₂ a b * modeUVec (w m) b) = 0
    rw [h0, mul_zero]
  have hv_A : ∀ m : Fin (N + 1),
      A₂.mulVec (modeVVec N β (k m) (w m)) = Real.sinh (modeGamma β (k m)) • modeUVec (w m) := fun m => by
    have hsh_pos : 0 < Real.sinh (modeGamma β (k m)) := Real.sinh_pos_iff.mpr (hγ_pos m)
    change A₂.mulVec ((1 / Real.sinh (modeGamma β (k m))) • A₂.mulVec (modeUVec (w m))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA2_sq, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hu_eig m, Matrix.mulVec_smul, hu_eig m, smul_smul]
    ext a; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hcs := Real.cosh_sq_sub_sinh_sq (modeGamma β (k m))
    have hsub : Real.cosh (modeGamma β (k m)) * Real.cosh (modeGamma β (k m)) * modeUVec (w m) a -
        modeUVec (w m) a = Real.sinh (modeGamma β (k m)) ^ 2 * modeUVec (w m) a := by
      calc Real.cosh (modeGamma β (k m)) * Real.cosh (modeGamma β (k m)) * modeUVec (w m) a -
            modeUVec (w m) a
          = (Real.cosh (modeGamma β (k m)) ^ 2 - 1) * modeUVec (w m) a := by ring
        _ = Real.sinh (modeGamma β (k m)) ^ 2 * modeUVec (w m) a := by
            rw [show Real.cosh (modeGamma β (k m)) ^ 2 - 1 = Real.sinh (modeGamma β (k m)) ^ 2 by linarith]
    rw [hsub]; field_simp [hsh_pos.ne']
  have hv_K : ∀ m : Fin (N + 1),
      K₂.mulVec (modeVVec N β (k m) (w m)) = Real.cosh (modeGamma β (k m)) • modeVVec N β (k m) (w m) := fun m => by
    change K₂.mulVec ((1 / Real.sinh (modeGamma β (k m))) • A₂.mulVec (modeUVec (w m))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKA_comm, ← Matrix.mulVec_mulVec, hu_eig m,
      Matrix.mulVec_smul, smul_comm]; rfl
  have hu_A : ∀ m : Fin (N + 1),
      A₂.mulVec (modeUVec (w m)) = Real.sinh (modeGamma β (k m)) • modeVVec N β (k m) (w m) := fun m => by
    have hsh_pos : 0 < Real.sinh (modeGamma β (k m)) := Real.sinh_pos_iff.mpr (hγ_pos m)
    change A₂.mulVec (modeUVec (w m)) =
      Real.sinh (modeGamma β (k m)) • ((1 / Real.sinh (modeGamma β (k m))) • A₂.mulVec (modeUVec (w m)))
    rw [smul_smul, mul_one_div_cancel hsh_pos.ne', one_smul]
  have heP_eig : ∀ m, M₂.mulVec (eP m) = Real.exp (modeGamma β (k m)) • eP m := fun m => by
    dsimp only [eP, modeEPlus]
    rw [hM2_eq, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hu_eig m, hv_K m, hu_A m, hv_A m]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show Real.exp (modeGamma β (k m)) = Real.cosh (modeGamma β (k m)) + Real.sinh (modeGamma β (k m)) from
      (Real.cosh_add_sinh _).symm]; ring
  have heM_eig : ∀ m, M₂.mulVec (eM m) = Real.exp (-modeGamma β (k m)) • eM m := fun m => by
    dsimp only [eM, modeEMinus]
    rw [hM2_eq, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, hu_eig m, hv_K m, hu_A m, hv_A m]
    ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show Real.exp (-modeGamma β (k m)) = Real.cosh (modeGamma β (k m)) - Real.sinh (modeGamma β (k m)) from
      (Real.cosh_sub_sinh _).symm]; ring
  have hJ_eP : ∀ m, J.mulVec (eP m) = eM m := fun m => by
    ext a
    simp only [J, kaufmanJ, Matrix.mulVec_diagonal, eP, eM, modeEPlus, modeEMinus,
      Pi.add_apply, Pi.sub_apply]
    by_cases ha : a.val % 2 = 0
    · rw [if_pos ha, one_mul, hv_odd m a ha]; ring
    · rw [if_neg ha]; simp [modeUVec, ha]
  have hu_dot : ∀ m n, dotProduct (modeUVec (w m)) (modeUVec (w n)) = if m = n then 1 / 2 else 0 := by
    intro m n
    rw [dotProduct, ← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
    have hodd : ∑ j : Fin (N + 1), modeUVec (w m) (splitEquiv (Sum.inr j)) *
        modeUVec (w n) (splitEquiv (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [splitEquiv, modeUVec]
    rw [hodd, add_zero]
    have heven : ∑ j : Fin (N + 1), modeUVec (w m) (splitEquiv (Sum.inl j)) *
        modeUVec (w n) (splitEquiv (Sum.inl j)) = (1 / 2 : ℝ) * dotProduct (w m) (w n) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, modeUVec,
        show (2 * j.val) % 2 = 0 by omega, ↓reduceIte, show (2 * j.val) / 2 = j.val by omega, Fin.eta]
      have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      calc 1 / Real.sqrt 2 * w m j * (1 / Real.sqrt 2 * w n j)
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (w m j * w n j) := by ring
        _ = 1 / 2 * (w m j * w n j) := by rw [hsq2]
    rw [heven, hw_ortho m n]; split_ifs <;> ring
  have hv_dot : ∀ m n, dotProduct (modeVVec N β (k m) (w m)) (modeVVec N β (k n) (w n)) =
      if m = n then 1 / 2 else 0 := by
    intro m n
    have hsh_m : 0 < Real.sinh (modeGamma β (k m)) := Real.sinh_pos_iff.mpr (hγ_pos m)
    have hsym : dotProduct (A₂.mulVec (modeUVec (w m))) (modeVVec N β (k n) (w n)) =
        dotProduct (modeUVec (w m)) (A₂.mulVec (modeVVec N β (k n) (w n))) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA2_symm]
    change dotProduct ((1 / Real.sinh (modeGamma β (k m))) • A₂.mulVec (modeUVec (w m))) _ = _
    rw [smul_dotProduct, smul_eq_mul, hsym, hv_A n, dotProduct_smul, smul_eq_mul, hu_dot m n]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; field_simp [hsh_m.ne']
    · simp [hmn]
  have huv_dot : ∀ m n, dotProduct (modeUVec (w m)) (modeVVec N β (k n) (w n)) = 0 := fun m n => by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a.val % 2 = 0
    · rw [hv_odd n a ha, mul_zero]
    · simp [modeUVec, ha]
  have hvu_dot : ∀ m n, dotProduct (modeVVec N β (k m) (w m)) (modeUVec (w n)) = 0 := fun m n => by
    rw [dotProduct_comm]; exact huv_dot n m
  have heP_dot : ∀ m n, dotProduct (eP m) (eP n) = if m = n then 1 else 0 := fun m n => by
    dsimp only [eP, modeEPlus]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu_dot, hv_dot, huv_dot, hvu_dot]
    split_ifs <;> norm_num
  have heM_dot : ∀ m n, dotProduct (eM m) (eM n) = if m = n then 1 else 0 := fun m n => by
    dsimp only [eM, modeEMinus]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu_dot, hv_dot, huv_dot, hvu_dot]
    split_ifs <;> norm_num
  have hePM_dot : ∀ m n, dotProduct (eP m) (eM n) = 0 := fun m n => by
    dsimp only [eP, eM, modeEPlus, modeEMinus]
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hu_dot, hv_dot, huv_dot, hvu_dot]
    split_ifs <;> norm_num
  -- Completeness of `{eP, eM}` in `ℝ^{2(N+1)}` via finite-dimensional orthogonal matrix transpose!
  have hcomplete : ∀ v : Fin (2 * (N + 1)) → ℝ,
      v = (∑ m : Fin (N + 1), dotProduct (eP m) v • eP m) +
          (∑ m : Fin (N + 1), dotProduct (eM m) v • eM m) := by
    let Q : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
      Matrix.of fun a b =>
        match splitEquiv.symm b with
        | Sum.inl m => eP m a
        | Sum.inr m => eM m a
    have hQtQ : Qᵀ * Q = 1 := by
      ext b₁ b₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      change dotProduct (fun a => Q a b₁) (fun a => Q a b₂) = if b₁ = b₂ then 1 else 0
      have hcol : ∀ b, (fun a => Q a b) = match splitEquiv.symm b with
          | Sum.inl m => eP m | Sum.inr m => eM m := fun b => by
        funext a; simp only [Q, Matrix.of_apply]; cases splitEquiv.symm b <;> rfl
      rw [hcol b₁, hcol b₂]
      cases hb1 : splitEquiv.symm b₁ with
      | inl m₁ =>
        cases hb2 : splitEquiv.symm b₂ with
        | inl m₂ =>
          rw [heP_dot m₁ m₂]
          by_cases hm : m₁ = m₂
          · subst hm; rw [if_pos rfl, if_pos (splitEquiv.symm.injective (hb1.trans hb2.symm))]
          · rw [if_neg hm, if_neg (fun h => hm (by have := hb1.symm.trans (congrArg splitEquiv.symm h |>.trans hb2); injection this))]
        | inr m₂ =>
          rw [hePM_dot m₁ m₂, if_neg (fun h => by have := hb1.symm.trans (congrArg splitEquiv.symm h |>.trans hb2); exact nomatch this)]
      | inr m₁ =>
        cases hb2 : splitEquiv.symm b₂ with
        | inl m₂ =>
          rw [dotProduct_comm, hePM_dot m₂ m₁, if_neg (fun h => by have := hb1.symm.trans (congrArg splitEquiv.symm h |>.trans hb2); exact nomatch this)]
        | inr m₂ =>
          rw [heM_dot m₁ m₂]
          by_cases hm : m₁ = m₂
          · subst hm; rw [if_pos rfl, if_pos (splitEquiv.symm.injective (hb1.trans hb2.symm))]
          · rw [if_neg hm, if_neg (fun h => hm (by have := hb1.symm.trans (congrArg splitEquiv.symm h |>.trans hb2); injection this))]
    have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
    intro v
    have hv1 : (Q * Qᵀ).mulVec v = v := by rw [hQQt, Matrix.one_mulVec]
    conv_lhs => rw [← hv1, ← Matrix.mulVec_mulVec]
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; dsimp only [Q, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
      · dsimp only [Q, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; dsimp only [Q, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
      · dsimp only [Q, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
  -- Completeness of `{w m}` in `ℝ^{N+1}`
  have hw_complete : ∀ x0 : Fin (N + 1) → ℝ, x0 = ∑ m : Fin (N + 1), dotProduct (w m) x0 • w m := by
    let W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i m => w m i
    have hWtW : Wᵀ * W = 1 := by
      ext m n; rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [W, dotProduct] using hw_ortho m n
    have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp hWtW
    intro x0
    have h1 : (W * Wᵀ).mulVec x0 = x0 := by rw [hWWt, Matrix.one_mulVec]
    conv_lhs => rw [← h1, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, W, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  -- Concrete reflection identities for every `x : ℕ`
  have hrefl : ∀ x : ℕ,
      let A := reflA N β k w x
      let B := reflB N β k w x
      let S := reflStilde N w x
      Aᵀ = A ∧ Bᵀ = B ∧ Sᵀ = S ∧ S * S = 1 ∧
      A + B = S ∧ A * A + B * B = 1 ∧ A * B + B * A = 0 := by
    intro x A B S
    have hSx_symm : (matSx2 N x)ᵀ = matSx2 N x := matSx2_isSymm N x
    have hSx_sq : matSx2 N x * matSx2 N x = 1 := matSx2_sq N x
    have hSx_J : matSx2 N x * J = J * matSx2 N x := matSx2_comm_kaufmanJ N x
    have hA_symm : Aᵀ = A := by
      ext m n
      simp only [A, reflA, Matrix.transpose_apply, Matrix.of_apply]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm, dotProduct_comm]
    have hB_symm : Bᵀ = B := by
      ext m n
      simp only [B, reflB, Matrix.transpose_apply, Matrix.of_apply]
      calc dotProduct (eP n) ((matSx2 N x).mulVec (eM m))
          = dotProduct (eP n) ((matSx2 N x).mulVec (J.mulVec (eP m))) := by rw [← hJ_eP m]
        _ = dotProduct (eP n) ((matSx2 N x * J).mulVec (eP m)) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct (eP n) ((J * matSx2 N x).mulVec (eP m)) := by rw [hSx_J]
        _ = dotProduct (eP n) (J.mulVec ((matSx2 N x).mulVec (eP m))) := by rw [← Matrix.mulVec_mulVec]
        _ = dotProduct (J.mulVec (eP n)) ((matSx2 N x).mulVec (eP m)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ_symm]
        _ = dotProduct (eM n) ((matSx2 N x).mulVec (eP m)) := by rw [hJ_eP n]
        _ = dotProduct ((matSx2 N x).mulVec (eM n)) (eP m) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm]
        _ = dotProduct (eP m) ((matSx2 N x).mulVec (eM n)) := dotProduct_comm _ _
    have hS_symm : Sᵀ = S := by
      ext m n
      simp only [S, reflStilde, Matrix.transpose_apply, Matrix.of_apply]
      have hsg : (sgnMat N x)ᵀ = sgnMat N x := by unfold sgnMat; simp
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg, dotProduct_comm]
    have hS_sq : S * S = 1 := by
      ext m n
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsg_sq : sgnMat N x * sgnMat N x = 1 := by
        unfold sgnMat; rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, sgnVal]
        by_cases hij : i = j
        · subst hij; split_ifs <;> norm_num
        · simp [hij]
      have hsg_symm : (sgnMat N x)ᵀ = sgnMat N x := by unfold sgnMat; simp
      have h1 : ∑ l : Fin (N + 1), S m l * S l n =
          dotProduct ((sgnMat N x).mulVec (w m)) ((sgnMat N x).mulVec (w n)) := by
        have hcomp := hw_complete ((sgnMat N x).mulVec (w n))
        conv_rhs => rw [hcomp]
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        dsimp only [S, reflStilde]; simp only [Matrix.of_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg_symm, dotProduct_comm (w l)]
        ring
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg_symm,
        Matrix.mulVec_mulVec, hsg_sq, Matrix.one_mulVec, hw_ortho m n]
    -- `A + B = S`: `eP n + eM n = 2 • modeUVec (w n)`
    have hAB_S : A + B = S := by
      ext m n
      simp only [A, B, S, reflA, reflB, reflStilde, Matrix.add_apply, Matrix.of_apply]
      rw [← dotProduct_add, ← Matrix.mulVec_add]
      have hsum_e : eP n + eM n = (2 : ℝ) • modeUVec (w n) := by
        ext a; simp only [eP, eM, modeEPlus, modeEMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsum_e, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [dotProduct, ← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
      have hodd : ∑ j : Fin (N + 1), eP m (splitEquiv (Sum.inr j)) *
          ((matSx2 N x).mulVec (modeUVec (w n)) (splitEquiv (Sum.inr j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [splitEquiv, matSx2, Matrix.mulVec_diagonal, modeUVec]
      rw [hodd, add_zero, Finset.mul_sum]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, eP, modeEPlus, Pi.add_apply,
        matSx2, sgnMat, Matrix.mulVec_diagonal, modeUVec, show (2 * j.val) % 2 = 0 by omega,
        ↓reduceIte, show (2 * j.val) / 2 = j.val by omega, Fin.eta, sgnVal]
      have hjlt : 2 * j.val < 2 * (N + 1) := by have := j.isLt; omega
      have hjev : (⟨2 * j.val, hjlt⟩ : Fin (2 * (N + 1))).val % 2 = 0 := by dsimp; omega
      rw [hv_odd m ⟨2 * j.val, hjlt⟩ hjev, add_zero]
      have hlt_iff : (2 * j.val < 2 * x) ↔ (j.val < x) := by omega
      have hsq2 : 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) = 1 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      by_cases h : j.val < x
      · rw [if_pos (hlt_iff.mpr h), if_pos h]
        calc 2 * (1 / Real.sqrt 2 * w m j * (-1 * (1 / Real.sqrt 2 * w n j)))
            = -(2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2))) * (w m j * w n j) := by ring
          _ = w m j * (-1 * w n j) := by rw [hsq2]; ring
      · rw [if_neg (mt hlt_iff.mp h), if_neg h]
        calc 2 * (1 / Real.sqrt 2 * w m j * (1 * (1 / Real.sqrt 2 * w n j)))
            = (2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2))) * (w m j * w n j) := by ring
          _ = w m j * (1 * w n j) := by rw [hsq2]; ring
    -- `⟨eM m, S_x eM n⟩ = A m n` and `⟨eM m, S_x eP n⟩ = B m n`
    have hMM : ∀ m n, dotProduct (eM m) ((matSx2 N x).mulVec (eM n)) = A m n := fun m n => by
      rw [← hJ_eP m, ← hJ_eP n, Matrix.mulVec_mulVec, hSx_J, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ_symm, Matrix.mulVec_mulVec,
        kaufmanJ_sq, Matrix.one_mulVec]; rfl
    have hMP : ∀ m n, dotProduct (eM m) ((matSx2 N x).mulVec (eP n)) = B m n := fun m n => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm, dotProduct_comm]
      have := congrFun (congrFun hB_symm n) m
      simpa [B, reflB, Matrix.transpose_apply] using this.symm
    -- `A * A + B * B = 1` from completeness of `{eP, eM}` on `S_x eP n`
    have hA2B2 : A * A + B * B = 1 := by
      ext m n
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
      have h1 : dotProduct ((matSx2 N x).mulVec (eP m)) ((matSx2 N x).mulVec (eP n)) =
          if m = n then 1 else 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm, Matrix.mulVec_mulVec,
          hSx_sq, Matrix.one_mulVec, heP_dot m n]
      rw [← h1]
      conv_rhs => rw [hcomplete ((matSx2 N x).mulVec (eP n))]
      rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hml : dotProduct ((matSx2 N x).mulVec (eP m)) (eP l) = A m l := by
          rw [dotProduct_comm]
          have := congrFun (congrFun hA_symm l) m
          simpa [A, reflA, Matrix.transpose_apply] using this.symm
        rw [hml]; dsimp only [A, reflA]; simp only [Matrix.of_apply]; ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hml : dotProduct ((matSx2 N x).mulVec (eP m)) (eM l) = B m l := by
          rw [dotProduct_comm, hMP l m]
          have := congrFun (congrFun hB_symm m) l
          simpa [B, reflB, Matrix.transpose_apply] using this
        have hln : dotProduct (eM l) ((matSx2 N x).mulVec (eP n)) = B l n := hMP l n
        rw [hml, hln]; ring
    -- `A * B + B * A = 0` from completeness of `{eP, eM}` on `S_x eM n`
    have hABBA : A * B + B * A = 0 := by
      ext m n
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
      have h1 : dotProduct ((matSx2 N x).mulVec (eP m)) ((matSx2 N x).mulVec (eM n)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm, Matrix.mulVec_mulVec,
          hSx_sq, Matrix.one_mulVec, hePM_dot m n]
      rw [← h1]
      conv_rhs => rw [hcomplete ((matSx2 N x).mulVec (eM n))]
      rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hml : dotProduct ((matSx2 N x).mulVec (eP m)) (eP l) = A m l := by
          rw [dotProduct_comm]
          have := congrFun (congrFun hA_symm l) m
          simpa [A, reflA, Matrix.transpose_apply] using this.symm
        rw [hml]; dsimp only [B, reflB]; simp only [Matrix.of_apply]; ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hml : dotProduct ((matSx2 N x).mulVec (eP m)) (eM l) = B m l := by
          rw [dotProduct_comm, hMP l m]
          have := congrFun (congrFun hB_symm m) l
          simpa [B, reflB, Matrix.transpose_apply] using this
        have hln : dotProduct (eM l) ((matSx2 N x).mulVec (eM n)) = A l n := hMM l n
        rw [hml, hln]; ring
    exact ⟨hA_symm, hB_symm, hS_symm, hS_sq, hAB_S, hA2B2, hABBA⟩
  exact ⟨fun m => ⟨hγ_gt_gap m, hγ_cosh m⟩, heP_eig, heM_eig, hJ_eP,
    heP_dot, heM_dot, hePM_dot, hcomplete, hrefl⟩

/-- **Exact infinite telescoping representations of `reflB` (Lemma 2.5(ii), eq. `str:Btel`):**
For every `1 ≤ x ≤ N`, `β > β_c`, and orthonormal Robin eigenbasis `(k, w)`,
setting `B₁ = diag(exp(-γ_m))`, `C₁_{mn} = ⟨e_m^+, [M₂, 𝒮_x] e_n^-⟩`, and
`C₂_{mn} = ⟨e_m^+, [𝒮_x, M₂⁻¹] e_n^-⟩`, every matrix entry `(m, n)` obeys both exact series:
`(ℬ_x)_{mn} = ∑' r, (B₁^{r+1} C₁ B₁^r)_{mn} = ∑' r, (B₁^r C₂ B₁^{r+1})_{mn}`. -/
theorem reflB_telescoping_hasSum {N x : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hw_eig : ∀ m : Fin (N + 1),
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0) :
    let eP := fun m => modeEPlus N β (k m) (w m)
    let eM := fun m => modeEMinus N β (k m) (w m)
    let B₁ := matB1 N β k
    let C₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun m n => dotProduct (eP m) ((kaufmanM2 N β * matSx2 N x - matSx2 N x * kaufmanM2 N β).mulVec (eM n))
    let C₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun m n => dotProduct (eP m) ((matSx2 N x * kaufmanM2Inv N β - kaufmanM2Inv N β * matSx2 N x).mulVec (eM n))
    (∀ m n : Fin (N + 1),
      HasSum (fun r : ℕ => (B₁ ^ (r + 1) * C₁ * B₁ ^ r) m n) (reflB N β k w x m n)) ∧
    (∀ m n : Fin (N + 1),
      HasSum (fun r : ℕ => (B₁ ^ r * C₂ * B₁ ^ (r + 1)) m n) (reflB N β k w x m n)) := by
  intro eP eM B₁ C₁ C₂
  obtain ⟨hγ, heP_eig, heM_eig, _, _, _, _, _, _⟩ :=
    concrete_kaufman_basis_and_reflection hN hβ hk hw_eig hw_ortho
  have hβstar_lt : betaStar β < β := betaStar_lt_of_gt_betaC hβ
  have hγ_pos : ∀ m, 0 < modeGamma β (k m) := fun m => by linarith [(hγ m).1]
  have hM2_symm : (kaufmanM2 N β)ᵀ = kaufmanM2 N β := kaufmanM2_isSymm N β
  have hM2Inv_symm : (kaufmanM2Inv N β)ᵀ = kaufmanM2Inv N β := by
    unfold kaufmanM2Inv
    have hJ : (kaufmanJ N)ᵀ = kaufmanJ N := by unfold kaufmanJ; simp
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, hM2_symm, Matrix.mul_assoc]
  have heP_inv : ∀ m, (kaufmanM2Inv N β).mulVec (eP m) = Real.exp (-modeGamma β (k m)) • eP m := fun m => by
    have h1 := congrArg (fun v => (kaufmanM2Inv N β).mulVec v) (heP_eig m)
    rw [Matrix.mulVec_mulVec, kaufmanM2Inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun v => Real.exp (-modeGamma β (k m)) • v) h1
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at h2
    exact h2.symm
  have heM_inv : ∀ m, (kaufmanM2Inv N β).mulVec (eM m) = Real.exp (modeGamma β (k m)) • eM m := fun m => by
    have h1 := congrArg (fun v => (kaufmanM2Inv N β).mulVec v) (heM_eig m)
    rw [Matrix.mulVec_mulVec, kaufmanM2Inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun v => Real.exp (modeGamma β (k m)) • v) h1
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h2
    exact h2.symm
  have hC1_eq : C₁ = matB1Inv N β k * reflB N β k w x - reflB N β k w x * B₁ := by
    ext m n
    simp only [C₁, matB1Inv, B₁, matB1, reflB, Matrix.of_apply, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM2_symm, heP_eig m, smul_dotProduct,
      smul_eq_mul, heM_eig n, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hC2_eq : C₂ = reflB N β k w x * matB1Inv N β k - B₁ * reflB N β k w x := by
    ext m n
    simp only [C₂, matB1Inv, B₁, matB1, reflB, Matrix.of_apply, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      heM_inv n, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct (eP m) ((kaufmanM2Inv N β).mulVec ((matSx2 N x).mulVec (eM n))) =
        Real.exp (-modeGamma β (k m)) * dotProduct (eP m) ((matSx2 N x).mulVec (eM n)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM2Inv_symm, heP_inv m,
        smul_dotProduct, smul_eq_mul]
    rw [h2]; ring
  have hB1_inv : B₁ * matB1Inv N β k = 1 := by
    ext m n; simp only [B₁, matB1, matB1Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : m = n
    · subst h; simp [← Real.exp_add]
    · simp [h]
  have hinv_B1 : matB1Inv N β k * B₁ = 1 := mul_eq_one_comm.mp hB1_inv
  have hB1_pow : ∀ r : ℕ, B₁ ^ r = Matrix.diagonal fun m => (Real.exp (-modeGamma β (k m))) ^ r := fun r => by
    induction r with
    | zero => ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | succ r ih =>
      rw [pow_succ, ih]; unfold B₁ matB1
      rw [Matrix.diagonal_mul_diagonal]; rfl
  have hrem_zero : ∀ m n : Fin (N + 1),
      Filter.Tendsto (fun M : ℕ => (B₁ ^ M * reflB N β k w x * B₁ ^ M) m n) Filter.atTop (nhds 0) := by
    intro m n
    have hterm : ∀ M : ℕ, (B₁ ^ M * reflB N β k w x * B₁ ^ M) m n =
        reflB N β k w x m n * (Real.exp (-(modeGamma β (k m) + modeGamma β (k n)))) ^ M := fun M => by
      rw [hB1_pow M, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      calc Real.exp ((M : ℝ) * -modeGamma β (k m)) * reflB N β k w x m n *
            Real.exp ((M : ℝ) * -modeGamma β (k n))
          = reflB N β k w x m n * (Real.exp ((M : ℝ) * -modeGamma β (k m)) *
            Real.exp ((M : ℝ) * -modeGamma β (k n))) := by ring
        _ = reflB N β k w x m n * Real.exp ((M : ℝ) * -(modeGamma β (k m) + modeGamma β (k n))) := by
            rw [← Real.exp_add]; congr 2; ring
    simp_rw [hterm]
    have hlt1 : Real.exp (-(modeGamma β (k m) + modeGamma β (k n))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [hγ_pos m, hγ_pos n])
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul (reflB N β k w x m n)
  constructor
  · intro m n
    have hterm : ∀ r : ℕ, (B₁ ^ (r + 1) * C₁ * B₁ ^ r) m n =
        (Real.exp (-modeGamma β (k m)) * C₁ m n) *
          (Real.exp (-(modeGamma β (k m) + modeGamma β (k n)))) ^ r := fun r => by
      rw [hB1_pow (r + 1), hB1_pow r, Matrix.mul_diagonal, Matrix.diagonal_mul, pow_succ',
        ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      calc Real.exp (-modeGamma β (k m)) * Real.exp ((r : ℝ) * -modeGamma β (k m)) * C₁ m n *
            Real.exp ((r : ℝ) * -modeGamma β (k n))
          = (Real.exp (-modeGamma β (k m)) * C₁ m n) *
            (Real.exp ((r : ℝ) * -modeGamma β (k m)) * Real.exp ((r : ℝ) * -modeGamma β (k n))) := by ring
        _ = (Real.exp (-modeGamma β (k m)) * C₁ m n) *
            Real.exp ((r : ℝ) * -(modeGamma β (k m) + modeGamma β (k n))) := by
            rw [← Real.exp_add]; congr 2; ring
    have hlt1 : Real.exp (-(modeGamma β (k m) + modeGamma β (k n))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [hγ_pos m, hγ_pos n])
    have hsum : Summable (fun r : ℕ => (B₁ ^ (r + 1) * C₁ * B₁ ^ r) m n) := by
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left _
    have hlim_has := hsum.hasSum.tendsto_sum_nat
    have hlim_tel : Filter.Tendsto (fun M : ℕ => ∑ r ∈ Finset.range M, (B₁ ^ (r + 1) * C₁ * B₁ ^ r) m n)
        Filter.atTop (nhds (reflB N β k w x m n)) := by
      have hpart : ∀ M : ℕ, ∑ r ∈ Finset.range M, (B₁ ^ (r + 1) * C₁ * B₁ ^ r) m n =
          reflB N β k w x m n - (B₁ ^ M * reflB N β k w x * B₁ ^ M) m n := fun M => by
        have hM := telescoping_B_first (B := reflB N β k w x) (Bm := B₁) hB1_inv M
        rw [← hC1_eq] at hM
        have hmn := congrFun (congrFun hM m) n
        simpa [Matrix.sum_apply, Matrix.sub_apply] using hmn
      simp_rw [hpart]
      simpa [sub_zero] using tendsto_const_nhds.sub (hrem_zero m n)
    have heq := tendsto_nhds_unique hlim_has hlim_tel
    rw [← heq]; exact hsum.hasSum
  · intro m n
    have hterm : ∀ r : ℕ, (B₁ ^ r * C₂ * B₁ ^ (r + 1)) m n =
        (C₂ m n * Real.exp (-modeGamma β (k n))) *
          (Real.exp (-(modeGamma β (k m) + modeGamma β (k n)))) ^ r := fun r => by
      rw [hB1_pow r, hB1_pow (r + 1), Matrix.mul_diagonal, Matrix.diagonal_mul, pow_succ',
        ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      calc Real.exp ((r : ℝ) * -modeGamma β (k m)) * C₂ m n *
            (Real.exp (-modeGamma β (k n)) * Real.exp ((r : ℝ) * -modeGamma β (k n)))
          = (C₂ m n * Real.exp (-modeGamma β (k n))) *
            (Real.exp ((r : ℝ) * -modeGamma β (k m)) * Real.exp ((r : ℝ) * -modeGamma β (k n))) := by ring
        _ = (C₂ m n * Real.exp (-modeGamma β (k n))) *
            Real.exp ((r : ℝ) * -(modeGamma β (k m) + modeGamma β (k n))) := by
            rw [← Real.exp_add]; congr 2; ring
    have hlt1 : Real.exp (-(modeGamma β (k m) + modeGamma β (k n))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [hγ_pos m, hγ_pos n])
    have hsum : Summable (fun r : ℕ => (B₁ ^ r * C₂ * B₁ ^ (r + 1)) m n) := by
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left _
    have hlim_has := hsum.hasSum.tendsto_sum_nat
    have hlim_tel : Filter.Tendsto (fun M : ℕ => ∑ r ∈ Finset.range M, (B₁ ^ r * C₂ * B₁ ^ (r + 1)) m n)
        Filter.atTop (nhds (reflB N β k w x m n)) := by
      have hpart : ∀ M : ℕ, ∑ r ∈ Finset.range M, (B₁ ^ r * C₂ * B₁ ^ (r + 1)) m n =
          reflB N β k w x m n - (B₁ ^ M * reflB N β k w x * B₁ ^ M) m n := fun M => by
        have hM := telescoping_B_second (B := reflB N β k w x) (B1 := B₁) (Bm := B₁) hinv_B1 M
        rw [← hC2_eq] at hM
        have hmn := congrFun (congrFun hM m) n
        simpa [Matrix.sum_apply, Matrix.sub_apply] using hmn
      simp_rw [hpart]
      simpa [sub_zero] using tendsto_const_nhds.sub (hrem_zero m n)
    have heq := tendsto_nhds_unique hlim_has hlim_tel
    rw [← heq]; exact hsum.hasSum

/-! ### Section 3: Concrete Fock-Space `H₂` Action of `σ_x^z` (Lemma 2.5(i), eq. `str:bb2`) -/

/-- Complex linear combination of `jwGammaTilde N`: `linG_N(u) = ∑_a (u_a : ℂ) • γ̃_a`. -/
noncomputable def linGamma (N : ℕ) (u : Fin (2 * (N + 1)) → ℝ) :
    Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  ∑ a : Fin (2 * (N + 1)), (u a : ℂ) • jwGammaTilde N a

/-- Concrete annihilation operator `b_m = (1/√2) linGamma (e_m^+)` on `H_{N+1}`. -/
noncomputable def fermB (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ)
    (m : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • linGamma N (modeEPlus N β (k m) (w m))

/-- Concrete creation operator `b_m† = (1/√2) linGamma (e_m^-)` on `H_{N+1}`. -/
noncomputable def fermBDag (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ)
    (m : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • linGamma N (modeEMinus N β (k m) (w m))

/-- **Exact Fock-space Bogoliubov rotation of `b_m` and `b_m†` by `σ_0^z σ_x^z` (Lemma 2.5(i)):**
`spinOpX N x * b_m * spinOpX N x = ∑_n (𝒜_x)_{mn} b_n + ∑_n (ℬ_x)_{mn} b_n†`
and
`spinOpX N x * b_m† * spinOpX N x = ∑_n (ℬ_x)_{mn} b_n + ∑_n (𝒜_x)_{mn} b_n†`. -/
theorem spinOpX_conj_fermB_and_fermBDag {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hw_eig : ∀ m : Fin (N + 1),
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    {x : Fin (N + 1)} (hx : 1 ≤ x.val) (m : Fin (N + 1)) :
    (spinOpX N x * fermB N β k w m * spinOpX N x =
      (∑ n : Fin (N + 1), (reflA N β k w x m n : ℂ) • fermB N β k w n) +
      (∑ n : Fin (N + 1), (reflB N β k w x m n : ℂ) • fermBDag N β k w n)) ∧
    (spinOpX N x * fermBDag N β k w m * spinOpX N x =
      (∑ n : Fin (N + 1), (reflB N β k w x m n : ℂ) • fermB N β k w n) +
      (∑ n : Fin (N + 1), (reflA N β k w x m n : ℂ) • fermBDag N β k w n)) := by
  obtain ⟨_, _, _, hJ_eP, _, _, _, hcomplete, hrefl⟩ :=
    concrete_kaufman_basis_and_reflection hN hβ hk hw_eig hw_ortho
  dsimp only at hJ_eP
  have hlin_add : ∀ u v : Fin (2 * (N + 1)) → ℝ,
      linGamma N (u + v) = linGamma N u + linGamma N v := fun u v => by
    unfold linGamma; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by simp [add_smul]
  have hlin_smul : ∀ (r : ℝ) (u : Fin (2 * (N + 1)) → ℝ),
      linGamma N (r • u) = (r : ℂ) • linGamma N u := fun r u => by
    unfold linGamma; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]
  have hlin_sum : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → Fin (2 * (N + 1)) → ℝ),
      linGamma N (∑ i ∈ s, f i) = ∑ i ∈ s, linGamma N (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      unfold linGamma
      simp only [Finset.sum_empty, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    | insert i s hi ih => rw [Finset.sum_insert hi, hlin_add, ih, Finset.sum_insert hi]
  have hlin_conj : ∀ u : Fin (2 * (N + 1)) → ℝ,
      spinOpX N x * linGamma N u * spinOpX N x = linGamma N ((matSx2 N x.val).mulVec u) := fun u => by
    unfold linGamma
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, spinOpX_conj_jwGammaTilde hx a, smul_smul]
    congr 1
    simp only [matSx2, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Complex.ofReal_mul]; ring
  have hA_symm := (hrefl x.val).1
  have hB_symm := (hrefl x.val).2.1
  have hSx_symm : (matSx2 N x.val)ᵀ = matSx2 N x.val := matSx2_isSymm N x.val
  have hSx_J : matSx2 N x.val * kaufmanJ N = kaufmanJ N * matSx2 N x.val := matSx2_comm_kaufmanJ N x.val
  have hJ_symm : (kaufmanJ N)ᵀ = kaufmanJ N := by unfold kaufmanJ; simp
  constructor
  · unfold fermB fermBDag
    rw [Matrix.mul_smul, Matrix.smul_mul, hlin_conj]
    have hexp := hcomplete ((matSx2 N x.val).mulVec (modeEPlus N β (k m) (w m)))
    conv_lhs => rw [hexp]
    rw [hlin_add, hlin_sum, hlin_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hlin_smul, smul_comm]
      congr 2
      have h1 : dotProduct (modeEPlus N β (k n) (w n)) ((matSx2 N x.val).mulVec (modeEPlus N β (k m) (w m))) =
          reflA N β k w x m n := by
        have := congrFun (congrFun hA_symm m) n
        simpa [reflA, Matrix.transpose_apply] using this
      exact h1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hlin_smul, smul_comm]
      congr 2
      have h1 : dotProduct (modeEMinus N β (k n) (w n)) ((matSx2 N x.val).mulVec (modeEPlus N β (k m) (w m))) =
          reflB N β k w x m n := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSx_symm, dotProduct_comm]; rfl
      exact h1
  · unfold fermB fermBDag
    rw [Matrix.mul_smul, Matrix.smul_mul, hlin_conj]
    have hexp := hcomplete ((matSx2 N x.val).mulVec (modeEMinus N β (k m) (w m)))
    conv_lhs => rw [hexp]
    rw [hlin_add, hlin_sum, hlin_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hlin_smul, smul_comm]
      congr 2
      have h1 : dotProduct (modeEPlus N β (k n) (w n)) ((matSx2 N x.val).mulVec (modeEMinus N β (k m) (w m))) =
          reflB N β k w x m n := by
        have := congrFun (congrFun hB_symm m) n
        simpa [reflB, Matrix.transpose_apply] using this
      exact h1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hlin_smul, smul_comm]
      congr 2
      have h1 : dotProduct (modeEMinus N β (k n) (w n)) ((matSx2 N x.val).mulVec (modeEMinus N β (k m) (w m))) =
          reflA N β k w x m n := by
        rw [← hJ_eP n, ← hJ_eP m, Matrix.mulVec_mulVec, hSx_J, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ_symm, Matrix.mulVec_mulVec,
          kaufmanJ_sq, Matrix.one_mulVec]
        have := congrFun (congrFun hA_symm m) n
        simpa [reflA, Matrix.transpose_apply] using this
      exact h1

/-- **Lemma 2.5(i) eq. `(str:bb2)`, exact Fock-space two-particle matrix-element theorem:**
Given ANY vacuum vector `Ω` annihilated by every `b_m` (`(b_m).mulVec Ω = 0`), any two-sided inverse
`C_x` of `reflA` (`C_x * A_x = 1`, `A_x * C_x = 1`) with `K_x = -(C_x * B_x)`, and any skew-symmetric
matrix `U` (`Uᵀ = -U`), setting `u_1 = (1/2) ∑_{p,q} U_{pq} (b_p† b_q†) Ω` and
`m_x = ∑_σ star(Ω σ) * (spinOpX N x).mulVec Ω σ`:
1. Exact Gaussian annihilation: `(b_m - ∑_n K_{mn} b_n†).mulVec ((spinOpX N x).mulVec Ω) = 0`;
2. Exact 2-particle vacuum-to-2p amplitude:
   `⟨Ω, b_n b_m σ_x^z Ω⟩ = m_x * K_x m n`;
3. Exact 2-particle matrix elements of `σ_x^z u_1` (eq. `str:bb2`):
   `⟨Ω, b_n b_m σ_x^z u_1⟩ = m_x * (C_x * U * C_x) m n + m_x * ((1/2) ∑_{p,q} K_x p q * U p q) * K_x m n`! -/
theorem fock_two_particle_spinOpX_action {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hw_eig : ∀ m : Fin (N + 1),
      let C := Real.cosh (2 * β)
      let c := Real.cosh (2 * betaStar β)
      let ρ0 := (C + 1) * (c - 1)
      let ρN := (C - 1) * (c - 1)
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    {x : Fin (N + 1)} (hx : 1 ≤ x.val)
    {Cx : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hCA : Cx * reflA N β k w x.val = 1) (hAC : reflA N β k w x.val * Cx = 1)
    {Ω : SpinCfg N → ℂ} (hΩ : ∀ m : Fin (N + 1), (fermB N β k w m).mulVec Ω = 0) :
    let b := fermB N β k w
    let bd := fermBDag N β k w
    let Kx := -(Cx * reflB N β k w x.val)
    let mx : ℂ := ∑ σ : SpinCfg N, star (Ω σ) * (spinOpX N x).mulVec Ω σ
    -- 1. Exact Gaussian annihilation `(b_m - ∑_n K_{mn} b_n†) (σ_x^z Ω) = 0`
    (∀ m : Fin (N + 1),
      (b m - ∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n).mulVec ((spinOpX N x).mulVec Ω) = 0) ∧
    -- 2. Exact 2-particle component of `σ_x^z Ω`: `⟨Ω, b_n b_m σ_x^z Ω⟩ = m_x K_{mn}`
    (∀ m n : Fin (N + 1),
      (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * spinOpX N x).mulVec Ω σ) =
        mx * (Kx m n : ℂ)) ∧
    -- 3. Exact `P_2 σ_x^z u_1` matrix elements (eq. `str:bb2`)
    (∀ (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ), Uᵀ = -U →
      let u1 : SpinCfg N → ℂ :=
        ((1 / 2 : ℂ) • ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), U p q • (bd p * bd q)).mulVec Ω
      let Ux : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
        (Cx.map Complex.ofReal) * U * (Cx.map Complex.ofReal)
      let innerKU : ℂ :=
        (1 / 2 : ℂ) * ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (Kx p q : ℂ) * U p q
      ∀ m n : Fin (N + 1),
        (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * spinOpX N x).mulVec u1 σ) =
          mx * Ux m n + mx * innerKU * (Kx m n : ℂ)) := by
  intro b bd Kx mx
  obtain ⟨_, _, _, hJ_eP, heP_dot, heM_dot, hePM_dot, _, hrefl⟩ :=
    concrete_kaufman_basis_and_reflection hN hβ hk hw_eig hw_ortho
  dsimp only at hJ_eP heP_dot heM_dot hePM_dot
  obtain ⟨hAsymm, hBsymm, _, _, _, hA2B2, hAB⟩ := hrefl x.val
  have hCsymm : Cxᵀ = Cx := symm_inv_of_symm hAsymm hCA hAC
  have hKskew : Kxᵀ = -Kx := skew_K hAsymm hBsymm hAB hCA hAC
  have hAK_C : reflA N β k w x.val + reflB N β k w x.val * Kx = Cx :=
    add_B_mul_K_eq_C hA2B2 hAB hCA hAC
  -- CAR and Hermiticity for `b` and `bd`
  have hCAR_lin : ∀ u v : Fin (2 * (N + 1)) → ℝ,
      linGamma N u * linGamma N v + linGamma N v * linGamma N u =
        ((2 * dotProduct u ((kaufmanJ N).mulVec v) : ℝ) : ℂ) • 1 := fun u v => by
    unfold linGamma
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ a : Fin (2 * (N + 1)),
        (∑ c : Fin (2 * (N + 1)), ((v c : ℂ) * (u a : ℂ)) • (jwGammaTilde N a * jwGammaTilde N c)) +
        (∑ c : Fin (2 * (N + 1)), ((u a : ℂ) * (v c : ℂ)) • (jwGammaTilde N c * jwGammaTilde N a)) =
        ((2 * (u a * ((kaufmanJ N).mulVec v a)) : ℝ) : ℂ) • (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) := fun a => by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ c : Fin (2 * (N + 1)),
          ((v c : ℂ) * (u a : ℂ)) • (jwGammaTilde N a * jwGammaTilde N c) +
          ((u a : ℂ) * (v c : ℂ)) • (jwGammaTilde N c * jwGammaTilde N a) =
          if c = a then ((2 * (u a * ((kaufmanJ N).mulVec v a)) : ℝ) : ℂ) • 1 else 0 := fun c => by
        rw [show (v c : ℂ) * (u a : ℂ) = (u a : ℂ) * (v c : ℂ) by ring, ← smul_add]
        by_cases hca : c = a
        · subst hca
          rw [if_pos rfl, jwGammaTilde_sq N c]
          simp only [kaufmanJ, Matrix.mulVec_diagonal]
          by_cases hev : c.val % 2 = 0
          · rw [if_pos hev, if_pos hev]; ext σ τ; simp; ring
          · rw [if_neg hev, if_neg hev]; ext σ τ; simp; ring
        · rw [if_neg hca, jwGammaTilde_anticomm N (Ne.symm hca), smul_zero]
      have hsum_t : ∑ c : Fin (2 * (N + 1)),
            (((v c : ℂ) * (u a : ℂ)) • (jwGammaTilde N a * jwGammaTilde N c) +
             ((u a : ℂ) * (v c : ℂ)) • (jwGammaTilde N c * jwGammaTilde N a)) =
          ∑ c : Fin (2 * (N + 1)),
            if c = a then ((2 * (u a * ((kaufmanJ N).mulVec v a)) : ℝ) : ℂ) • 1 else 0 :=
        Finset.sum_congr rfl fun c _ => hterm c
      rw [hsum_t, Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
    rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.sum_smul]
    congr 1
    rw [dotProduct, Finset.mul_sum, Complex.ofReal_sum]
  have hlin_H : ∀ u : Fin (2 * (N + 1)) → ℝ, (linGamma N u)ᴴ = linGamma N ((kaufmanJ N).mulVec u) := fun u => by
    unfold linGamma
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, jwGammaTilde_conjTranspose N a]
    simp only [kaufmanJ, Matrix.mulVec_diagonal]
    by_cases hev : a.val % 2 = 0
    · rw [if_pos hev, if_pos hev, one_mul]
    · rw [if_neg hev, if_neg hev, neg_one_mul, Complex.ofReal_neg, neg_smul, smul_neg]
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hbd_H : ∀ m, (bd m)ᴴ = b m := fun m => by
    dsimp only [bd, b, fermBDag, fermB]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hlin_H]
    congr 2
    rw [← hJ_eP m, Matrix.mulVec_mulVec, kaufmanJ_sq, Matrix.one_mulVec]
  have hCAR_bb : ∀ m n, b m * b n + b n * b m = 0 := fun m n => by
    dsimp only [b, fermB]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← smul_add, hCAR_lin, hJ_eP n, hePM_dot m n]; simp
  have hCAR_dd : ∀ m n, bd m * bd n + bd n * bd m = 0 := fun m n => by
    dsimp only [bd, fermBDag]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← smul_add, hCAR_lin]
    have hJM : (kaufmanJ N).mulVec (modeEMinus N β (k n) (w n)) = modeEPlus N β (k n) (w n) := by
      rw [← hJ_eP n, Matrix.mulVec_mulVec, kaufmanJ_sq, Matrix.one_mulVec]
    rw [hJM, dotProduct_comm, hePM_dot n m]; simp
  have hCAR_bd : ∀ m n, b m * bd n + bd n * b m = if m = n then 1 else 0 := fun m n => by
    dsimp only [b, bd, fermB, fermBDag]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← smul_add, hCAR_lin]
    have hJM : (kaufmanJ N).mulVec (modeEMinus N β (k n) (w n)) = modeEPlus N β (k n) (w n) := by
      rw [← hJ_eP n, Matrix.mulVec_mulVec, kaufmanJ_sq, Matrix.one_mulVec]
    rw [hJM, heP_dot m n, hsq2, smul_smul]
    split_ifs <;> simp
  -- Step 1: Exact Gaussian annihilation `(b m - ∑ n, K_{mn} bd n) |Φ_x⟩ = 0`
  set Φx : SpinCfg N → ℂ := (spinOpX N x).mulVec Ω
  have hAnn : ∀ m : Fin (N + 1),
      (b m - ∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n).mulVec Φx = 0 := by
    intro m
    have hzero_p : ∀ p : Fin (N + 1),
        ((∑ n : Fin (N + 1), (reflA N β k w x p n : ℂ) • b n) +
         (∑ n : Fin (N + 1), (reflB N β k w x p n : ℂ) • bd n)).mulVec Φx = 0 := fun p => by
      rw [← (spinOpX_conj_fermB_and_fermBDag hN hβ hk hw_eig hw_ortho hx p).1]
      dsimp only [Φx]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, spinOpX_sq, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hΩ p, Matrix.mulVec_zero]
    have hsum : ∑ p : Fin (N + 1), (Cx m p : ℂ) •
        (((∑ n : Fin (N + 1), (reflA N β k w x p n : ℂ) • b n) +
          (∑ n : Fin (N + 1), (reflB N β k w x p n : ℂ) • bd n)).mulVec Φx) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hzero_p p, smul_zero]
    have hlhs : ∑ p : Fin (N + 1), (Cx m p : ℂ) •
        (((∑ n : Fin (N + 1), (reflA N β k w x p n : ℂ) • b n) +
          (∑ n : Fin (N + 1), (reflB N β k w x p n : ℂ) • bd n)).mulVec Φx) =
        (b m - ∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n).mulVec Φx := by
      have hmat : (∑ p : Fin (N + 1), (Cx m p : ℂ) •
          ((∑ n : Fin (N + 1), (reflA N β k w x p n : ℂ) • b n) +
           (∑ n : Fin (N + 1), (reflB N β k w x p n : ℂ) • bd n))) =
          b m - ∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n := by
        simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
        have h1 : ∑ n : Fin (N + 1), ∑ p : Fin (N + 1), ((Cx m p : ℂ) * (reflA N β k w x p n : ℂ)) • b n = b m := by
          have ht : ∀ n : Fin (N + 1),
              ∑ p : Fin (N + 1), ((Cx m p : ℂ) * (reflA N β k w x p n : ℂ)) • b n =
                if m = n then b n else 0 := fun n => by
            rw [← Finset.sum_smul]
            have hca := congrFun (congrFun hCA m) n
            simp only [Matrix.mul_apply, Matrix.one_apply] at hca
            have hcaC : ∑ p : Fin (N + 1), (Cx m p : ℂ) * (reflA N β k w x p n : ℂ) =
                if m = n then (1 : ℂ) else 0 := by
              simp_rw [← Complex.ofReal_mul]
              rw [← Complex.ofReal_sum, hca]
              split_ifs <;> simp
            rw [hcaC]; split_ifs <;> simp
          simp_rw [ht]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
        have h2 : ∑ n : Fin (N + 1), ∑ p : Fin (N + 1), ((Cx m p : ℂ) * (reflB N β k w x p n : ℂ)) • bd n =
            -∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_smul, ← neg_smul]
          congr 1
          have hkx : Kx m n = -∑ p : Fin (N + 1), Cx m p * reflB N β k w x p n := by
            dsimp only [Kx]; simp [Matrix.mul_apply]
          rw [hkx, Complex.ofReal_neg, neg_neg, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ => by simp
        rw [h1, h2, sub_eq_add_neg]
      rw [← hmat]
      ext σ
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
    rw [← hlhs]; exact hsum
  have hb_Φx : ∀ m : Fin (N + 1), (b m).mulVec Φx =
      (∑ n : Fin (N + 1), (Kx m n : ℂ) • bd n).mulVec Φx := fun m => by
    have h := hAnn m
    rw [Matrix.sub_mulVec] at h
    exact sub_eq_zero.mp h
  -- Helper: `⟨Ω, (bd r).mulVec v⟩ = 0` for any `v`
  have hinner_bd_zero : ∀ (r : Fin (N + 1)) (v : SpinCfg N → ℂ),
      (∑ σ : SpinCfg N, star (Ω σ) * (bd r).mulVec v σ) = 0 := fun r v => by
    have hadj : (∑ σ : SpinCfg N, star (Ω σ) * (bd r).mulVec v σ) =
        ∑ τ : SpinCfg N, star ((bd r)ᴴ.mulVec Ω τ) * v τ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hadj, hbd_H r, hΩ r]; simp
  -- Step 2: Exact 2-particle vacuum-to-2p amplitude `⟨Ω, b_n b_m σ_x^z Ω⟩ = m_x K_{mn}`
  have h2p_vac : ∀ m n : Fin (N + 1),
      (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * spinOpX N x).mulVec Ω σ) =
        mx * (Kx m n : ℂ) := by
    intro m n
    have hmv : (b n * b m * spinOpX N x).mulVec Ω =
        (Kx m n : ℂ) • Φx - ∑ r : Fin (N + 1), (Kx m r : ℂ) • (bd r).mulVec ((b n).mulVec Φx) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb_Φx m]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hcomm : ∀ r : Fin (N + 1),
          (b n).mulVec ((bd r).mulVec Φx) =
            (if n = r then Φx else 0) - (bd r).mulVec ((b n).mulVec Φx) := fun r => by
        have hcar := hCAR_bd n r
        have h1 : (b n * bd r).mulVec Φx + (bd r * b n).mulVec Φx = if n = r then Φx else 0 := by
          rw [← Matrix.add_mulVec, hcar]; split_ifs <;> simp
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
        exact eq_sub_of_add_eq h1
      simp_rw [hcomm, smul_sub, Finset.sum_sub_distrib]
      congr 1
      have hite : ∀ r : Fin (N + 1),
          (Kx m r : ℂ) • (if n = r then Φx else 0) = if r = n then (Kx m r : ℂ) • Φx else 0 := fun r => by
        by_cases h : r = n
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hite]; simp
    rw [hmv]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hzero_tail : ∑ σ : SpinCfg N, ∑ r : Fin (N + 1),
        star (Ω σ) * ((Kx m r : ℂ) * (bd r).mulVec ((b n).mulVec Φx) σ) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hpull : ∑ σ : SpinCfg N, star (Ω σ) * ((Kx m r : ℂ) * (bd r).mulVec ((b n).mulVec Φx) σ) =
          (Kx m r : ℂ) * ∑ σ : SpinCfg N, star (Ω σ) * (bd r).mulVec ((b n).mulVec Φx) σ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hpull, hinner_bd_zero r, mul_zero]
    rw [hzero_tail, sub_zero]
    dsimp only [mx, Φx]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by ring
  -- Step 3: Exact Fock-space action `(spinOpX N x * (bd p * bd q)).mulVec Ω`
  have hsingle_bd : ∀ q : Fin (N + 1),
      (spinOpX N x * bd q).mulVec Ω =
        (∑ s : Fin (N + 1), (Cx q s : ℂ) • bd s).mulVec Φx := by
    intro q
    have hconj := (spinOpX_conj_fermB_and_fermBDag hN hβ hk hw_eig hw_ortho hx q).2
    have h1 : (spinOpX N x * bd q).mulVec Ω = (spinOpX N x * bd q * spinOpX N x).mulVec Φx := by
      dsimp only [Φx]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, spinOpX_sq, Matrix.mul_one]
    rw [h1, hconj, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hstep1 : ∑ r : Fin (N + 1), ((reflB N β k w x q r : ℂ) • b r).mulVec Φx =
        ∑ s : Fin (N + 1), (∑ r : Fin (N + 1), (reflB N β k w x q r : ℂ) * (Kx r s : ℂ)) • (bd s).mulVec Φx := by
      have hr : ∀ r : Fin (N + 1), ((reflB N β k w x q r : ℂ) • b r).mulVec Φx =
          ∑ s : Fin (N + 1), ((reflB N β k w x q r : ℂ) * (Kx r s : ℂ)) • (bd s).mulVec Φx := fun r => by
        rw [Matrix.smul_mulVec, hb_Φx r, Matrix.sum_mulVec, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, smul_smul]
      simp_rw [hr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_smul]
    rw [hstep1, ← Finset.sum_add_distrib, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← add_smul]
    congr 1
    have hqs := congrFun (congrFun hAK_C q) s
    simp only [Matrix.add_apply, Matrix.mul_apply] at hqs
    have hqsC : (∑ r : Fin (N + 1), (reflB N β k w x q r : ℂ) * (Kx r s : ℂ)) +
        (reflA N β k w x q s : ℂ) = (Cx q s : ℂ) := by
      rw [← hqs, Complex.ofReal_add, Complex.ofReal_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun r _ => by simp
    exact hqsC
  have hdouble_bd : ∀ p q : Fin (N + 1),
      (spinOpX N x * (bd p * bd q)).mulVec Ω =
        (∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
          ((Cx p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s)).mulVec Φx +
        (Kx p q : ℂ) • Φx := by
    intro p q
    have hconj := (spinOpX_conj_fermB_and_fermBDag hN hβ hk hw_eig hw_ortho hx p).2
    have h1 : (spinOpX N x * (bd p * bd q)).mulVec Ω =
        (spinOpX N x * bd p * spinOpX N x).mulVec ((spinOpX N x * bd q).mulVec Ω) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (spinOpX N x) (spinOpX N x), spinOpX_sq, Matrix.one_mul]
    rw [h1, hconj, hsingle_bd q, Matrix.add_mulVec]
    -- First part: `(∑ r, B_{pr} b_r) (∑ s, C_{qs} bd_s Φx)`
    have hpart1 : (∑ r : Fin (N + 1), (reflB N β k w x p r : ℂ) • b r).mulVec
        ((∑ s : Fin (N + 1), (Cx q s : ℂ) • bd s).mulVec Φx) =
        (Kx p q : ℂ) • Φx +
        (∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
          (((reflB N β k w x * Kx) p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s)).mulVec Φx := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.smul_sum, smul_smul]
      have hcomm : ∀ r s : Fin (N + 1),
          (b r).mulVec ((bd s).mulVec Φx) =
            (if r = s then Φx else 0) +
            ∑ t : Fin (N + 1), (Kx r t : ℂ) • (bd t * bd s).mulVec Φx := fun r s => by
        have hcar := hCAR_bd r s
        have h1 : (b r * bd s).mulVec Φx + (bd s * b r).mulVec Φx = if r = s then Φx else 0 := by
          rw [← Matrix.add_mulVec, hcar]; split_ifs <;> simp
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
        have hsub : (b r).mulVec ((bd s).mulVec Φx) =
            (if r = s then Φx else 0) - (bd s).mulVec ((b r).mulVec Φx) := eq_sub_of_add_eq h1
        rw [hsub, hb_Φx r, Matrix.sum_mulVec, Matrix.mulVec_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← smul_neg]
        congr 1
        have hanti : -(bd s * bd t) = bd t * bd s := (eq_neg_of_add_eq_zero_left (hCAR_dd t s)).symm
        rw [← Matrix.neg_mulVec, hanti]
      simp_rw [hcomm, smul_add, Finset.sum_add_distrib]
      congr 1
      · -- Contraction term `∑ s r, C_{qs} B_{pr} δ_{rs} Φx = K_{pq} Φx`
        have hinner : ∀ s : Fin (N + 1),
            ∑ r : Fin (N + 1), ((Cx q s : ℂ) * (reflB N β k w x p r : ℂ)) • (if r = s then Φx else 0) =
              ((reflB N β k w x p s : ℂ) * (Cx q s : ℂ)) • Φx := fun s => by
          have ht : ∀ r : Fin (N + 1),
              ((Cx q s : ℂ) * (reflB N β k w x p r : ℂ)) • (if r = s then Φx else 0) =
              if r = s then ((reflB N β k w x p r : ℂ) * (Cx q s : ℂ)) • Φx else 0 := fun r => by
            by_cases h : r = s
            · subst h; rw [if_pos rfl, if_pos rfl, mul_comm]
            · rw [if_neg h, if_neg h, smul_zero]
          have hsum_ht : ∑ r : Fin (N + 1), ((Cx q s : ℂ) * (reflB N β k w x p r : ℂ)) • (if r = s then Φx else 0) =
              ∑ r : Fin (N + 1), if r = s then ((reflB N β k w x p r : ℂ) * (Cx q s : ℂ)) • Φx else 0 :=
            Finset.sum_congr rfl fun r _ => ht r
          rw [hsum_ht, Finset.sum_ite_eq', if_pos (Finset.mem_univ s)]
        have hsum_in : ∑ s : Fin (N + 1), ∑ r : Fin (N + 1),
            ((Cx q s : ℂ) * (reflB N β k w x p r : ℂ)) • (if r = s then Φx else 0) =
            (∑ s : Fin (N + 1), (reflB N β k w x p s : ℂ) * (Cx q s : ℂ)) • Φx := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun s _ => hinner s
        rw [hsum_in]
        congr 1
        have hBC : reflB N β k w x * Cx = Kx := mul_right_eq_neg_mul_left hAB hCA hAC
        have hpq := congrFun (congrFun hBC p) q
        simp only [Matrix.mul_apply] at hpq
        rw [← hpq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hCqr : Cx q r = Cx r q := by
          have := congrFun (congrFun hCsymm r) q; simpa [Matrix.transpose_apply] using this
        rw [hCqr, Complex.ofReal_mul]
      · -- Double creation term
        have hpush : ∑ s : Fin (N + 1), ∑ r : Fin (N + 1),
            ((Cx q s : ℂ) * (reflB N β k w x p r : ℂ)) •
              ∑ t : Fin (N + 1), (Kx r t : ℂ) • (bd t * bd s).mulVec Φx =
            ∑ s : Fin (N + 1), ∑ r : Fin (N + 1), ∑ t : Fin (N + 1),
              ((reflB N β k w x p r : ℂ) * (Cx q s : ℂ) * (Kx r t : ℂ)) • (bd t * bd s).mulVec Φx := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [smul_smul]; congr 1; ring
        rw [hpush]
        have hswap : ∀ s : Fin (N + 1),
            ∑ r : Fin (N + 1), ∑ t : Fin (N + 1),
              ((reflB N β k w x p r : ℂ) * (Cx q s : ℂ) * (Kx r t : ℂ)) • (bd t * bd s).mulVec Φx =
            ∑ t : Fin (N + 1), (((reflB N β k w x * Kx) p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s).mulVec Φx := fun s => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by rw [Complex.ofReal_mul]; ring
        have hswap_all : ∑ s : Fin (N + 1), ∑ r : Fin (N + 1), ∑ t : Fin (N + 1),
            ((reflB N β k w x p r : ℂ) * (Cx q s : ℂ) * (Kx r t : ℂ)) • (bd t * bd s).mulVec Φx =
            ∑ s : Fin (N + 1), ∑ t : Fin (N + 1),
              (((reflB N β k w x * Kx) p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s).mulVec Φx :=
          Finset.sum_congr rfl fun s _ => hswap s
        rw [hswap_all, Finset.sum_comm]
    -- Second part: `(∑ t, A_{pt} bd_t) (∑ s, C_{qs} bd_s Φx)`
    have hpart2 : (∑ t : Fin (N + 1), (reflA N β k w x p t : ℂ) • bd t).mulVec
        ((∑ s : Fin (N + 1), (Cx q s : ℂ) • bd s).mulVec Φx) =
        (∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
          ((reflA N β k w x p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s)).mulVec Φx := by
      conv_lhs => rw [Matrix.sum_mulVec]
      conv_rhs => rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum, Finset.smul_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, Matrix.mulVec_mulVec]
    rw [hpart1, hpart2, add_comm ((Kx p q : ℂ) • Φx), add_assoc, add_comm ((Kx p q : ℂ) • Φx), ← add_assoc]
    congr 1
    rw [← Matrix.add_mulVec]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← add_smul, ← add_mul]
    congr 2
    have hpt := congrFun (congrFun hAK_C p) t
    simp only [Matrix.add_apply] at hpt
    rw [← hpt, Complex.ofReal_add, add_comm]
  -- Helper: `⟨Ω, b_n b_m (bd t * bd s) Φx⟩ = (δ_{mt} δ_{ns} - δ_{ms} δ_{nt}) * mx`
  have h2p_bd : ∀ m n t s : Fin (N + 1),
      (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * (bd t * bd s)).mulVec Φx σ) =
        (if m = t ∧ n = s then mx else 0) - (if m = s ∧ n = t then mx else 0) := by
    intro m n t s
    -- Commute `b m` past `bd t * bd s`:
    -- `b m * (bd t * bd s) = δ_{mt} bd s - δ_{ms} bd t + (bd t * bd s) * b m`
    have hbm_pass : b m * (bd t * bd s) =
        (if m = t then bd s else 0) - (if m = s then bd t else 0) + (bd t * bd s) * b m := by
      have c1 : b m * bd t = (if m = t then 1 else 0) - bd t * b m := eq_sub_of_add_eq (hCAR_bd m t)
      have c2 : b m * bd s = (if m = s then 1 else 0) - bd s * b m := eq_sub_of_add_eq (hCAR_bd m s)
      calc b m * (bd t * bd s)
          = (b m * bd t) * bd s := (Matrix.mul_assoc _ _ _).symm
        _ = ((if m = t then 1 else 0) - bd t * b m) * bd s := by rw [c1]
        _ = (if m = t then bd s else 0) - bd t * (b m * bd s) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc]; split_ifs <;> simp
        _ = (if m = t then bd s else 0) - bd t * ((if m = s then 1 else 0) - bd s * b m) := by rw [c2]
        _ = (if m = t then bd s else 0) - (if m = s then bd t else 0) + (bd t * bd s) * b m := by
            rw [Matrix.mul_sub, Matrix.mul_assoc]; split_ifs <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    -- Now multiply on the left by `b n` and commute `b n` past `bd s`, `bd t`, `bd t * bd s`:
    have hbn_bd : ∀ r : Fin (N + 1),
        (∑ σ : SpinCfg N, star (Ω σ) * (b n * bd r).mulVec Φx σ) =
          if n = r then mx else 0 := fun r => by
      have c : b n * bd r = (if n = r then 1 else 0) - bd r * b n := eq_sub_of_add_eq (hCAR_bd n r)
      rw [c, Matrix.sub_mulVec]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Matrix.mulVec_mulVec]
      rw [hinner_bd_zero r, sub_zero]
      split_ifs <;> simp [mx, Φx]
    -- Also `⟨Ω, b_n * (bd t * bd s * b_m) Φx⟩ = 0` because every term leaves a `bd` on the left!
    have hbn_rem : (∑ σ : SpinCfg N, star (Ω σ) * (b n * (bd t * bd s * b m)).mulVec Φx σ) = 0 := by
      have hpass : b n * (bd t * bd s) =
          (if n = t then bd s else 0) - (if n = s then bd t else 0) + (bd t * bd s) * b n := by
        have c1 : b n * bd t = (if n = t then 1 else 0) - bd t * b n := eq_sub_of_add_eq (hCAR_bd n t)
        have c2 : b n * bd s = (if n = s then 1 else 0) - bd s * b n := eq_sub_of_add_eq (hCAR_bd n s)
        calc b n * (bd t * bd s) = (b n * bd t) * bd s := (Matrix.mul_assoc _ _ _).symm
          _ = ((if n = t then 1 else 0) - bd t * b n) * bd s := by rw [c1]
          _ = (if n = t then bd s else 0) - bd t * (b n * bd s) := by
              rw [Matrix.sub_mul, Matrix.mul_assoc]; split_ifs <;> simp
          _ = (if n = t then bd s else 0) - bd t * ((if n = s then 1 else 0) - bd s * b n) := by rw [c2]
          _ = (if n = t then bd s else 0) - (if n = s then bd t else 0) + (bd t * bd s) * b n := by
              rw [Matrix.mul_sub, Matrix.mul_assoc]; split_ifs <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      rw [← Matrix.mul_assoc, hpass, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mulVec, Matrix.sub_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ σ : SpinCfg N, star (Ω σ) * ((if n = t then bd s else 0) * b m).mulVec Φx σ) = 0 := by
        split_ifs
        · rw [← Matrix.mulVec_mulVec]; exact hinner_bd_zero s _
        · simp
      have h2 : (∑ σ : SpinCfg N, star (Ω σ) * ((if n = s then bd t else 0) * b m).mulVec Φx σ) = 0 := by
        split_ifs
        · rw [← Matrix.mulVec_mulVec]; exact hinner_bd_zero t _
        · simp
      have h3 : (∑ σ : SpinCfg N, star (Ω σ) * ((bd t * bd s) * b n * b m).mulVec Φx σ) = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        exact hinner_bd_zero t _
      rw [h1, h2, h3]; ring
    rw [Matrix.mul_assoc (b n) (b m), hbm_pass, Matrix.mul_add, Matrix.mul_sub,
      Matrix.add_mulVec, Matrix.sub_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hbn_rem, add_zero]
    congr 1
    · by_cases hmt : m = t
      · subst hmt; simp only [↓reduceIte, true_and]; exact hbn_bd s
      · simp [hmt]
    · by_cases hms : m = s
      · subst hms; simp only [↓reduceIte, true_and]; exact hbn_bd t
      · simp [hms]
  -- Assemble Step 3 for arbitrary skew-symmetric `U`
  refine ⟨hAnn, h2p_vac, fun U hU m n => ?_⟩
  set u1 : SpinCfg N → ℂ :=
    ((1 / 2 : ℂ) • ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), U p q • (bd p * bd q)).mulVec Ω
  set Ux : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    (Cx.map Complex.ofReal) * U * (Cx.map Complex.ofReal)
  set innerKU : ℂ :=
    (1 / 2 : ℂ) * ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (Kx p q : ℂ) * U p q
  change (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * spinOpX N x).mulVec u1 σ) =
    mx * Ux m n + mx * innerKU * (Kx m n : ℂ)
  have hUx_skew : Uxᵀ = -Ux := by
    dsimp only [Ux]
    have hCmap_symm : (Cx.map Complex.ofReal)ᵀ = Cx.map Complex.ofReal := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
      have := congrFun (congrFun hCsymm i) j; simpa [Matrix.transpose_apply] using this
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hCmap_symm, hU, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hspin_u1 : (spinOpX N x).mulVec u1 =
      ((1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (bd t * bd s)).mulVec Φx +
      innerKU • Φx := by
    dsimp only [u1]
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_sum]
    simp_rw [Matrix.mul_sum, Matrix.mul_smul]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, hdouble_bd, smul_add, Finset.sum_add_distrib, smul_add]
    congr 1
    · -- First term equals `((1/2) • ∑ t s, Ux t s • (bd t * bd s)).mulVec Φx`
      congr 1
      have hlhs_exp : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
          U p q • (∑ t : Fin (N + 1), ∑ s : Fin (N + 1), ((Cx p t : ℂ) * (Cx q s : ℂ)) • (bd t * bd s)).mulVec Φx =
          ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
            (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.sum_mulVec, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.sum_mulVec, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, smul_smul]
      have hrhs_exp : (∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (bd t * bd s)).mulVec Φx =
          ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (bd t * bd s).mulVec Φx := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun s _ => Matrix.smul_mulVec _ _ _
      rw [hlhs_exp, hrhs_exp]
      -- Swap sums `(p, q, t, s) → (t, s, p, q)`
      have hswap1 : ∀ p : Fin (N + 1),
          ∑ q : Fin (N + 1), ∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
            (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx =
          ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), ∑ q : Fin (N + 1),
            (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx := fun p => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      have hswap1_all : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
          (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx =
          ∑ p : Fin (N + 1), ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), ∑ q : Fin (N + 1),
            (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx :=
        Finset.sum_congr rfl fun p _ => hswap1 p
      rw [hswap1_all, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcoll : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
          (U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx =
          (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), U p q * ((Cx p t : ℂ) * (Cx q s : ℂ))) • (bd t * bd s).mulVec Φx := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_smul.symm
      rw [hcoll]
      congr 1
      dsimp only [Ux]
      rw [Matrix.mul_apply]
      have hmul2 : ∑ q : Fin (N + 1), (Cx.map Complex.ofReal * U) t q * (Cx.map Complex.ofReal) q s =
          ∑ q : Fin (N + 1), ∑ p : Fin (N + 1), (Cx t p : ℂ) * U p q * (Cx q s : ℂ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.map_apply]
      conv_rhs => rw [hmul2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hCtp : Cx t p = Cx p t := by
        have := congrFun (congrFun hCsymm t) p; simpa [Matrix.transpose_apply] using this.symm
      rw [hCtp]; ring
    · -- Second term equals `innerKU • Φx`
      dsimp only [innerKU]
      have h2coll : (1 / 2 : ℂ) • ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), U p q • (Kx p q : ℂ) • Φx =
          ((1 / 2 : ℂ) * ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (Kx p q : ℂ) * U p q) • Φx := by
        have hin : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), U p q • (Kx p q : ℂ) • Φx =
            (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (Kx p q : ℂ) * U p q) • Φx := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun q _ => by rw [smul_smul, mul_comm]
        rw [hin, smul_smul]
      exact h2coll
  -- Apply `b n * b m` and pair with `⟨Ω, ·⟩`
  rw [← Matrix.mulVec_mulVec u1 (b n * b m) (spinOpX N x), hspin_u1,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hterm2 : (∑ σ : SpinCfg N, star (Ω σ) * (innerKU * (b n * b m).mulVec Φx σ)) =
      mx * innerKU * (Kx m n : ℂ) := by
    have hpull : (∑ σ : SpinCfg N, star (Ω σ) * (innerKU * (b n * b m).mulVec Φx σ)) =
        innerKU * (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * spinOpX N x).mulVec Ω σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [Φx]; rw [Matrix.mulVec_mulVec]; ring
    rw [hpull, h2p_vac m n]; ring
  have hterm1 : (∑ σ : SpinCfg N, star (Ω σ) *
        (b n * b m).mulVec (((1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (bd t * bd s)).mulVec Φx) σ) =
      mx * Ux m n := by
    have hvec : (b n * b m).mulVec (((1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (bd t * bd s)).mulVec Φx) =
        (1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (b n * b m * (bd t * bd s)).mulVec Φx := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
      congr 1
      rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [hvec]
    have hpull1 : (∑ σ : SpinCfg N, star (Ω σ) *
          ((1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (b n * b m * (bd t * bd s)).mulVec Φx) σ) =
        (1 / 2 : ℂ) * ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s *
          (∑ σ : SpinCfg N, star (Ω σ) * (b n * b m * (bd t * bd s)).mulVec Φx σ) := by
      have h1 : ∀ σ : SpinCfg N,
          star (Ω σ) * ((1 / 2 : ℂ) • ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s • (b n * b m * (bd t * bd s)).mulVec Φx) σ =
          ∑ t : Fin (N + 1), ∑ s : Fin (N + 1),
            (1 / 2 : ℂ) * (Ux t s * (star (Ω σ) * (b n * b m * (bd t * bd s)).mulVec Φx σ)) := fun σ => by
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
      rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpull1]
    simp_rw [h2p_bd m n, mul_sub, Finset.sum_sub_distrib]
    have hA : ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s * (if m = t ∧ n = s then mx else 0) =
        Ux m n * mx := by
      trans (∑ t : Fin (N + 1), if t = m then Ux t n * mx else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t = m
        · subst ht; simp only [↓reduceIte, true_and]
          have hs : ∀ s : Fin (N + 1), Ux t s * (if n = s then mx else 0) =
              if s = n then Ux t s * mx else 0 := fun s => by
            by_cases h : s = n
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hs]; simp
        · simp [ht, Ne.symm ht]
      · simp
    have hB : ∑ t : Fin (N + 1), ∑ s : Fin (N + 1), Ux t s * (if m = s ∧ n = t then mx else 0) =
        Ux n m * mx := by
      trans (∑ t : Fin (N + 1), if t = n then Ux t m * mx else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t = n
        · subst ht; simp only [↓reduceIte, and_true]
          have hs : ∀ s : Fin (N + 1), Ux t s * (if m = s then mx else 0) =
              if s = m then Ux t s * mx else 0 := fun s => by
            by_cases h : s = m
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hs]; simp
        · simp [ht, Ne.symm ht]
      · simp
    rw [hA, hB]
    have hnm : Ux n m = -Ux m n := by
      have := congrFun (congrFun hUx_skew m) n
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hnm]; ring
  rw [hterm1, hterm2]

end IsingAiryLowerBound.Proofs
