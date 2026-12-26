-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.StripReflection
public import IsingAiryLowerBound.Proofs.RobinEigenmodes
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Dyadic Momentum-Shell Decay and Operator-Norm Bounds (Lemma 2.5(iii))

Proves the momentum-shell operator-norm and Hilbert–Schmidt estimates of Lemma 2.5(iii) on the
concrete `(N + 1) × (N + 1)` reflection matrices `reflStilde`, `reflA`, `reflB`, `C_x`, `K_x`,
`matB1Pow`, and `H_1 = R diag(γ_m)`:

1. Euclidean `ℓ²` norm (`l2Norm`), Hilbert–Schmidt norm (`hsNorm`), shell projections `shellProj`,
   and elementary operator-norm / triangle / Cauchy–Schwarz inequalities.
2. Exact physical-parameter bounds on `kappaR R = 2 R (β_R - β^*(β_R))` (`2 < kappaR R < 4` for
   ALL `R > 0`), and single-fermion energy bounds on every dyadic momentum shell `momShell R k j`:
   - `momShell_card_le`: `(momShell R k j).card ≤ 9 * W * 2^j` (from `π / (3 W R)` spacing);
   - `modeGamma_le_on_momShell`: `modeGamma (betaR R) (k m) ≤ 12 * 2^j / R`;
   - `two_pow_le_R_mul_modeGamma`: `2^j ≤ R * modeGamma (betaR R) (k m)`;
   - `lowEnergy_subset_momShell_zero`: `{m | R * γ_m ≤ 1.8 κ} ⊆ momShell R k 0` for ALL `R ≥ 16`.
3. **Unconditional eq. `(str:Sshell)` (`reflStilde_shell_opNorm_le`)**: for ALL `W ≥ 1`, `R > 0`,
   `1 ≤ x ≤ N`, `j, ℓ : ℕ`, and `v : Fin (N + 1) → ℝ`,
   `l2Norm ((shellProj (J ℓ) * reflStilde N w x * shellProj (J j)).mulVec v) ≤
     270 * (min (2^j) (2^ℓ) / max (2^j) (2^ℓ))^(1/2) * l2Norm v`.
4. **Eq. `(str:Kshell)` (`reflK_shell_hs_and_opNorm_le`)**: derives the shell HS and operator-norm
   bounds for `B₁^{n/2} K P_{J_ℓ}` directly from the `(str:Khs)` HS hypothesis.
5. **Eq. `(str:Cshell)` (`reflC_shell_opNorm_le`)** and **eq. `(str:BClow)`
   (`reflC_low_and_H1_neg_quarter_opNorm_le`)**: derives the shell, low-energy, and `H₁^{-1/4}`
   operator-norm bounds for `B₁^{n/2} C_x` directly from `C_x = (1 - K_x) S̃_x`, `(str:Sshell)`,
   `(str:Kshell)`, and the proved dyadic geometric sums.
-/

namespace IsingAiryLowerBound.Proofs

open Matrix BigOperators

/-! ### Section 1: Euclidean `ℓ²` Norm, Hilbert–Schmidt Norm, and Shell Projections -/

/-- Squared Euclidean `ℓ²` norm on `Fin M → ℝ`. -/
def l2NormSq {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, v i ^ 2

/-- Euclidean `ℓ²` norm on `Fin M → ℝ`. -/
noncomputable def l2Norm {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

/-- Squared Hilbert–Schmidt (Frobenius) norm on `Matrix (Fin M) (Fin M) ℝ`. -/
def hsNormSq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, A i j ^ 2

/-- Hilbert–Schmidt (Frobenius) norm on `Matrix (Fin M) (Fin M) ℝ`. -/
noncomputable def hsNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  Real.sqrt (hsNormSq A)

/-- Diagonal orthogonal projection onto a subset `J : Finset (Fin M)`. -/
def shellProj {M : ℕ} (J : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i : Fin M => if i ∈ J then (1 : ℝ) else 0

theorem l2NormSq_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2Norm_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {M : ℕ} (v : Fin M → ℝ) : l2Norm v ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

theorem hsNormSq_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNorm_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

theorem hsNorm_sq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : hsNorm A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

theorem l2Norm_zero {M : ℕ} : l2Norm (0 : Fin M → ℝ) = 0 := by
  simp [l2Norm, l2NormSq]

theorem l2Norm_neg {M : ℕ} (v : Fin M → ℝ) : l2Norm (-v) = l2Norm v := by
  unfold l2Norm l2NormSq; simp

/-- Cauchy–Schwarz inequality on `Fin M → ℝ`: `|u ⬝ᵥ v| ≤ l2Norm u * l2Norm v`. -/
theorem abs_dotProduct_le_l2Norm {M : ℕ} (u v : Fin M → ℝ) :
    |dotProduct u v| ≤ l2Norm u * l2Norm v := by
  have hsq : dotProduct u v ^ 2 ≤ l2NormSq u * l2NormSq v := by
    simpa [dotProduct, l2NormSq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) u v)
  have h1 : |dotProduct u v| ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]; exact hsq
  exact le_of_sq_le_sq h1 (mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))

theorem dotProduct_le_l2Norm {M : ℕ} (u v : Fin M → ℝ) :
    dotProduct u v ≤ l2Norm u * l2Norm v :=
  (le_abs_self _).trans (abs_dotProduct_le_l2Norm u v)

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {M : ℕ} (u v : Fin M → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hsq : l2Norm (u + v) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : l2NormSq (u + v) = l2NormSq u + 2 * dotProduct u v + l2NormSq v := by
      unfold l2NormSq dotProduct
      have h : ∀ i : Fin M, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun _ => by ring
      simp only [Pi.add_apply]
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]
    linarith [dotProduct_le_l2Norm u v]
  exact le_of_sq_le_sq hsq (add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))

theorem l2Norm_sub_le {M : ℕ} (u v : Fin M → ℝ) :
    l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  rw [sub_eq_add_neg]
  exact (l2Norm_add_le u (-v)).trans (by rw [l2Norm_neg])

theorem l2Norm_sum_le {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → Fin M → ℝ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- Operator-norm bound by Hilbert–Schmidt norm: `l2Norm (A.mulVec v) ≤ hsNorm A * l2Norm v`. -/
theorem l2Norm_mulVec_le_hsNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) :
    l2Norm (A.mulVec v) ≤ hsNorm A * l2Norm v := by
  have hsq : l2Norm (A.mulVec v) ^ 2 ≤ (hsNorm A * l2Norm v) ^ 2 := by
    rw [l2Norm_sq, mul_pow, hsNorm_sq, l2Norm_sq]
    unfold l2NormSq hsNormSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, dotProduct] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) (fun j => A i j) v)
  exact le_of_sq_le_sq hsq (mul_nonneg (hsNorm_nonneg A) (l2Norm_nonneg v))

/-- Orthogonal matrices preserve `l2Norm`. -/
theorem l2Norm_mulVec_of_orth {M : ℕ} {S : Matrix (Fin M) (Fin M) ℝ} (hS : Sᵀ * S = 1)
    (v : Fin M → ℝ) : l2Norm (S.mulVec v) = l2Norm v := by
  unfold l2Norm
  congr 1
  have hdot : l2NormSq (S.mulVec v) = dotProduct (S.mulVec v) (S.mulVec v) := by
    unfold l2NormSq dotProduct
    refine Finset.sum_congr rfl fun i _ => sq _
  have hdotv : l2NormSq v = dotProduct v v := by
    unfold l2NormSq dotProduct
    refine Finset.sum_congr rfl fun i _ => sq _
  rw [hdot, hdotv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hS, Matrix.one_mulVec]

/-- Diagonal operator-norm bound. -/
theorem l2Norm_mulVec_diag_le {M : ℕ} (d : Fin M → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i : Fin M, |d i| ≤ C) (v : Fin M → ℝ) :
    l2Norm ((Matrix.diagonal d).mulVec v) ≤ C * l2Norm v := by
  have hsq : l2Norm ((Matrix.diagonal d).mulVec v) ^ 2 ≤ (C * l2Norm v) ^ 2 := by
    rw [l2Norm_sq, mul_pow, l2Norm_sq]
    unfold l2NormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, mul_pow]
    have hdi : d i ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (d i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (l2Norm_nonneg v))

theorem l2Norm_shellProj_le {M : ℕ} (J : Finset (Fin M)) (v : Fin M → ℝ) :
    l2Norm ((shellProj J).mulVec v) ≤ l2Norm v := by
  unfold shellProj
  simpa [one_mul] using
    l2Norm_mulVec_diag_le (fun i : Fin M => if i ∈ J then (1 : ℝ) else 0) zero_le_one
      (fun i => by split_ifs <;> norm_num) v

theorem shellProj_mul_self {M : ℕ} (J : Finset (Fin M)) :
    shellProj J * shellProj J = shellProj J := by
  unfold shellProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> norm_num

theorem hsNormSq_transpose {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    hsNormSq Aᵀ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  rfl

theorem hsNorm_transpose {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    hsNorm Aᵀ = hsNorm A := by
  unfold hsNorm; rw [hsNormSq_transpose]

theorem shellProj_isSymm {M : ℕ} (J : Finset (Fin M)) : (shellProj J)ᵀ = shellProj J := by
  unfold shellProj; simp

/-- Orthogonality of `reflStilde N w x` from orthonormality of `{w m}`. -/
theorem reflStilde_orth {N : ℕ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    (x : ℕ) :
    (reflStilde N w x)ᵀ * reflStilde N w x = 1 := by
  set S := reflStilde N w x
  have hS_symm : Sᵀ = S := by
    ext m n; simp only [S, reflStilde, Matrix.transpose_apply, Matrix.of_apply]
    have hsg : (sgnMat N x)ᵀ = sgnMat N x := by unfold sgnMat; simp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg, dotProduct_comm]
  rw [hS_symm]
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i m => w m i
  have hUtU : Uᵀ * U = 1 := by
    ext m n; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [U, dotProduct] using hw_ortho m n
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hw_comp : ∀ u : Fin (N + 1) → ℝ, u = ∑ m : Fin (N + 1), dotProduct (w m) u • w m := by
    intro u
    have h1 : (U * Uᵀ).mulVec u = u := by rw [hUUt, Matrix.one_mulVec]
    conv_lhs => rw [← h1, ← Matrix.mulVec_mulVec]
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, U, Matrix.of_apply]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  ext m n; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsg_symm : (sgnMat N x)ᵀ = sgnMat N x := by unfold sgnMat; simp
  have hsg_sq : sgnMat N x * sgnMat N x = 1 := by
    unfold sgnMat; rw [Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply, sgnVal]
    by_cases h : a = b
    · subst h; split_ifs <;> norm_num
    · simp [h]
  have h1 : ∑ l : Fin (N + 1), S m l * S l n =
      dotProduct ((sgnMat N x).mulVec (w m)) ((sgnMat N x).mulVec (w n)) := by
    conv_rhs => rw [hw_comp ((sgnMat N x).mulVec (w n))]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    dsimp only [S, reflStilde]; simp only [Matrix.of_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg_symm, dotProduct_comm (w l)]
    ring
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg_symm, Matrix.mulVec_mulVec,
    hsg_sq, Matrix.one_mulVec, hw_ortho m n]

/-! ### Section 2: Elementary Trig / Hyperbolic Bounds & Exact `kappaR` Bounds -/

/-- Jordan's inequality on `[0, π / 2]`: `(2 / π) * x ≤ sin x`. -/
theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have h := Real.mul_le_sin hx0 hxpi
  linarith

/-- Lower bound `sin x ≥ x - x^3 / 6` for `x ≥ 0`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := fun u => by
      have hcos := Real.hasDerivAt_cos u
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by ring)
      have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-u) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hsq.div_const 2)).congr_deriv (by ring)
      exact (hcos.sub hpoly).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u _ => (hg' u).continuousAt.continuousWithinAt)
        (fun u _ => (hg' u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hg' u).deriv]
          linarith [Real.sin_le hu.1.le])
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hf' : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
    have hsin := Real.hasDerivAt_sin u
    have hcu : HasDerivAt (fun y : ℝ => y ^ 3) (3 * u ^ 2) u :=
      (hasDerivAt_pow 3 u).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - u ^ 2 / 2) u :=
      ((hasDerivAt_id u).sub (hcu.div_const 6)).congr_deriv (by ring)
    exact hsin.sub hpoly
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u _ => (hf' u).continuousAt.continuousWithinAt)
      (fun u _ => (hf' u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hf' u).deriv]
        linarith [h1 u hu.1.le])
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [f] at this hf0; linarith

/-- Elementary bound `1 + x^2 / 2 ≤ cosh x` for ALL `x ≥ 0`. -/
theorem one_add_sq_div_two_le_cosh {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    let g : ℝ → ℝ := fun u => Real.sinh u - u
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ u, HasDerivAt g (Real.cosh u - 1) u := fun u =>
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u _ => (hg' u).continuousAt.continuousWithinAt)
        (fun u _ => (hg' u).differentiableAt.differentiableWithinAt)
        (fun u _ => by rw [(hg' u).deriv]; linarith [Real.one_le_cosh u])
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun u => Real.cosh u - (1 + u ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf' : ∀ u, HasDerivAt f (Real.sinh u - u) u := fun u => by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have hp : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2) u u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hsq.div_const 2)).congr_deriv (by ring)
    exact (Real.hasDerivAt_cosh u).sub hp
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u _ => (hf' u).continuousAt.continuousWithinAt)
      (fun u _ => (hf' u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(hf' u).deriv]; linarith [hsh u hu.1.le])
  have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [f] at this hf0; linarith

/-- Elementary bound `cosh 1 < 2`. -/
theorem cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Elementary bound `cosh x ≤ 1 + x^2` on `[0, 1]`. -/
theorem cosh_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + x ^ 2 := by
  have hsh : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.sinh t ≤ 2 * t := fun t ht0 ht1 => by
    let g : ℝ → ℝ := fun u => 2 * u - Real.sinh u
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ u, HasDerivAt g (2 - Real.cosh u) u := fun u =>
      (((hasDerivAt_id u).const_mul 2).congr_deriv (by ring)).sub (Real.hasDerivAt_sinh u)
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u _ => (hg' u).continuousAt.continuousWithinAt)
        (fun u _ => (hg' u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hg' u).deriv]
          have hcu : Real.cosh u ≤ Real.cosh 1 := by
            rw [Real.cosh_le_cosh, abs_of_nonneg hu.1.le, abs_of_nonneg zero_le_one]
            exact le_trans hu.2.le ht1
          linarith [cosh_one_lt_two])
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun u => 1 + u ^ 2 - Real.cosh u
  have hf0 : f 0 = 0 := by simp [f]
  have hf' : ∀ u, HasDerivAt f (2 * u - Real.sinh u) u := fun u => by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    exact (((hasDerivAt_const u (1 : ℝ)).add hsq).sub (Real.hasDerivAt_cosh u)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u _ => (hf' u).continuousAt.continuousWithinAt)
      (fun u _ => (hf' u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hf' u).deriv]
        linarith [hsh u hu.1.le (le_trans hu.2.le hx1)])
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [f] at this hf0; linarith

/-- Elementary bound `cosh x ≤ 1 + x^2 / 2 + x^4 / 12` on `[0, 1]`. -/
theorem cosh_le_quad_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 12 := by
  have h3 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.sinh t ≤ t + t ^ 3 / 3 := fun t ht0 ht1 => by
    let g : ℝ → ℝ := fun u => u + u ^ 3 / 3 - Real.sinh u
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ u, HasDerivAt g (1 + u ^ 2 - Real.cosh u) u := fun u => by
      have hcu : HasDerivAt (fun y : ℝ => y ^ 3) (3 * u ^ 2) u :=
        (hasDerivAt_pow 3 u).congr_deriv (by ring)
      exact (((hasDerivAt_id u).add (hcu.div_const 3)).sub (Real.hasDerivAt_sinh u)).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u _ => (hg' u).continuousAt.continuousWithinAt)
        (fun u _ => (hg' u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu; rw [(hg' u).deriv]
          linarith [cosh_le_one_add_sq hu.1.le (le_trans hu.2.le ht1)])
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun u => 1 + u ^ 2 / 2 + u ^ 4 / 12 - Real.cosh u
  have hf0 : f 0 = 0 := by simp [f]
  have hf' : ∀ u, HasDerivAt f (u + u ^ 3 / 3 - Real.sinh u) u := fun u => by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have hq : HasDerivAt (fun y : ℝ => y ^ 4) (4 * u ^ 3) u :=
      (hasDerivAt_pow 4 u).congr_deriv (by ring)
    exact ((((hasDerivAt_const u (1 : ℝ)).add (hsq.div_const 2)).add (hq.div_const 12)).sub
      (Real.hasDerivAt_cosh u)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u _ => (hf' u).continuousAt.continuousWithinAt)
      (fun u _ => (hf' u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu; rw [(hf' u).deriv]
        linarith [h3 u hu.1.le (le_trans hu.2.le hx1)])
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [f] at this hf0; linarith

/-- Exact global bounds `2 < kappaR R < 4` for EVERY `R > 0`:
since `f(β) = β - β^*(β)` satisfies `f(β_c) = 0` and `f'(β) = 1 + 1 / sinh(2 β) ∈ (1, 2)` for
all `β > β_c`, the mean value theorem gives `1 / R < β_R - β^*(β_R) < 2 / R`. -/
theorem two_lt_kappaR_lt_four {R : ℝ} (hR : 0 < R) :
    2 < kappaR R ∧ kappaR R < 4 := by
  have hbc : betaStar betaC = betaC := by
    have hsh : Real.sinh (2 * betaStar betaC) = Real.sinh (2 * betaC) := by
      have h1 := sinh_mul_sinh_betaStar betaC_pos
      rw [sinh_two_betaC, one_mul] at h1
      rw [h1, sinh_two_betaC]
    linarith [Real.sinh_injective hsh]
  let f : ℝ → ℝ := fun β => β - betaStar β
  have hf_bc : f betaC = 0 := by dsimp only [f]; linarith
  have hf_deriv : ∀ β : ℝ, 0 < β → HasDerivAt f (1 + 1 / Real.sinh (2 * β)) β := fun β hβ => by
    have hsh : Real.sinh β ≠ 0 := (Real.sinh_pos_iff.mpr hβ).ne'
    have hch : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
    have hratio : Real.cosh β / Real.sinh β ≠ 0 := div_ne_zero hch hsh
    have hq : HasDerivAt (fun x => Real.cosh x / Real.sinh x)
        (-1 / Real.sinh β ^ 2) β := by
      refine ((Real.hasDerivAt_cosh β).div (Real.hasDerivAt_sinh β) hsh).congr_deriv ?_
      have hcs := Real.cosh_sq_sub_sinh_sq β
      field_simp [hsh]; linarith
    have hlog : HasDerivAt (fun x => Real.log (Real.cosh x / Real.sinh x))
        ((-1 / Real.sinh β ^ 2) / (Real.cosh β / Real.sinh β)) β :=
      hq.log hratio
    have hbs : HasDerivAt betaStar (-1 / Real.sinh (2 * β)) β := by
      unfold betaStar
      refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hs2 := Real.sinh_two_mul β
      rw [hs2]; field_simp [hsh, hch]
    exact ((hasDerivAt_id β).sub hbs).congr_deriv (by ring)
  have hβ_gt : betaC < betaR R := by unfold betaR; linarith [one_div_pos.mpr hR]
  have hcont : ContinuousOn f (Set.Icc betaC (betaR R)) := fun x hx =>
    (hf_deriv x (lt_of_lt_of_le betaC_pos hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo betaC (betaR R)) := fun x hx =>
    (hf_deriv x (lt_trans betaC_pos hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hmc⟩ := exists_deriv_eq_slope f hβ_gt hcont hdiff
  have hξ_d : deriv f ξ = 1 + 1 / Real.sinh (2 * ξ) :=
    (hf_deriv ξ (lt_trans betaC_pos hξ.1)).deriv
  have hsh_gt1 : 1 < Real.sinh (2 * ξ) := by
    rw [← sinh_two_betaC]
    exact Real.sinh_strictMono (by linarith [hξ.1])
  have hinv_pos : 0 < 1 / Real.sinh (2 * ξ) := one_div_pos.mpr (by linarith)
  have hinv_lt1 : 1 / Real.sinh (2 * ξ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hsh_gt1
  have hsub : betaR R - betaC = 1 / R := by unfold betaR; ring
  have hkap : kappaR R = 2 * ((f (betaR R) - f betaC) / (betaR R - betaC)) := by
    unfold kappaR
    rw [hf_bc, sub_zero, hsub]
    dsimp only [f]
    field_simp [hR.ne']
  rw [hkap, ← hmc, hξ_d]
  constructor <;> linarith

/-- Upper bound `modeGamma (betaR R) k ≤ kappaR R / R + k` for ALL `R > 0` and ALL `k ≥ 0`. -/
theorem modeGamma_le_kappaR_div_add {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k) :
    modeGamma (betaR R) k ≤ kappaR R / R + k := by
  have hκ0 : 0 < kappaR R := by linarith [(two_lt_kappaR_lt_four hR).1]
  have ha : 0 ≤ kappaR R / R := by positivity
  have h2eq : 2 * (betaR R - betaStar (betaR R)) = kappaR R / R := by
    unfold kappaR; field_simp [hR.ne']
  have harg : 1 ≤ Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k / 2) ^ 2 := by
    linarith [Real.one_le_cosh (2 * (betaR R - betaStar (betaR R))), sq_nonneg (Real.sin (k / 2))]
  have hcosh_g : Real.cosh (modeGamma (betaR R) k) =
      Real.cosh (kappaR R / R) + 2 * Real.sin (k / 2) ^ 2 := by
    unfold modeGamma; rw [cosh_invCosh harg, h2eq]
  have hsin_le : 2 * Real.sin (k / 2) ^ 2 ≤ k ^ 2 / 2 := by
    have hs_abs : |Real.sin (k / 2)| ≤ k / 2 := by
      by_cases hle : k / 2 ≤ Real.pi
      · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle)]
        exact Real.sin_le (by linarith)
      · push Not at hle
        exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
    have hsq : Real.sin (k / 2) ^ 2 ≤ (k / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
    nlinarith
  have hcosh_le : Real.cosh (modeGamma (betaR R) k) ≤ Real.cosh (kappaR R / R + k) := by
    rw [hcosh_g, Real.cosh_add]
    have hch_ge1 : 1 ≤ Real.cosh (kappaR R / R) := Real.one_le_cosh _
    have hch_k : 1 + k ^ 2 / 2 ≤ Real.cosh k := one_add_sq_div_two_le_cosh hk
    have hsh_nn : 0 ≤ Real.sinh (kappaR R / R) * Real.sinh k :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr hk)
    nlinarith
  have hg_nn : 0 ≤ modeGamma (betaR R) k := by
    unfold modeGamma invCosh
    exact Real.log_nonneg (by linarith [Real.sqrt_nonneg ((Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k / 2) ^ 2) ^ 2 - 1)])
  rw [Real.cosh_le_cosh, abs_of_nonneg hg_nn, abs_of_nonneg (add_nonneg ha hk)] at hcosh_le
  exact hcosh_le

/-! ### Section 3: Dyadic Momentum Shells `momShell R k j` and Shell Estimates -/

/-- Dyadic momentum shell `J_j` (`j = 0`: `R k_m ≤ 2 κ`; `j ≥ 1`: `2^j κ < R k_m ≤ 2^{j+1} κ`). -/
noncomputable def momShell {N : ℕ} (R : ℝ) (k : Fin (N + 1) → ℝ) (j : ℕ) : Finset (Fin (N + 1)) :=
  if j = 0 then
    Finset.univ.filter fun m : Fin (N + 1) => R * k m ≤ 2 * kappa
  else
    Finset.univ.filter fun m : Fin (N + 1) =>
      (2 : ℝ) ^ j * kappa < R * k m ∧ R * k m ≤ (2 : ℝ) ^ (j + 1) * kappa

theorem mem_momShell_upper {N : ℕ} {R : ℝ} {k : Fin (N + 1) → ℝ} {j : ℕ} {m : Fin (N + 1)}
    (hm : m ∈ momShell R k j) : R * k m ≤ (2 : ℝ) ^ (j + 1) * kappa := by
  unfold momShell at hm
  split_ifs at hm with hj
  · subst hj; simpa using (Finset.mem_filter.mp hm).2
  · exact (Finset.mem_filter.mp hm).2.2

theorem mem_momShell_lower {N : ℕ} {R : ℝ} {k : Fin (N + 1) → ℝ} {j : ℕ} (hj : 1 ≤ j)
    {m : Fin (N + 1)} (hm : m ∈ momShell R k j) :
    (2 : ℝ) ^ j * kappa < R * k m := by
  unfold momShell at hm
  rw [ite_eq_right (by omega)] at hm
  exact (Finset.mem_filter.mp hm).2.1

theorem momShell_disjoint {N : ℕ} (R : ℝ) (k : Fin (N + 1) → ℝ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (momShell R k j₁) (momShell R k j₂) := by
  rw [Finset.disjoint_left]
  intro m h1 h2
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hne.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hup := mem_momShell_upper h1
  have hlo := mem_momShell_lower (by omega : 1 ≤ j₂) h2
  have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hκ : (0 : ℝ) < kappa := by unfold kappa; norm_num
  nlinarith

/-- Every mode `m` with `0 < k m < π` belongs to a unique dyadic shell `momShell R k j` with
`j < ⌈R * π / kappa⌉₊ + 1`. -/
theorem exists_mem_momShell {N : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin (N + 1) → ℝ}
    {m : Fin (N + 1)} (hm_pos : 0 < k m) (hm_pi : k m < Real.pi) :
    ∃ j < Nat.ceil (R * Real.pi / kappa) + 1, m ∈ momShell R k j := by
  set Jmax : ℕ := Nat.ceil (R * Real.pi / kappa) + 1
  have hκ : (0 : ℝ) < kappa := by unfold kappa; norm_num
  have hcov : R * k m ≤ (2 : ℝ) ^ Jmax * kappa := by
    have h1 : R * k m < R * Real.pi := mul_lt_mul_of_pos_left hm_pi hR
    have h2 : R * Real.pi / kappa ≤ (Nat.ceil (R * Real.pi / kappa) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (R * Real.pi / kappa) : ℝ)) < (2 : ℝ) ^ Jmax := by
      have hnat : Nat.ceil (R * Real.pi / kappa) < 2 ^ Jmax :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have h4 : R * Real.pi ≤ (2 : ℝ) ^ Jmax * kappa := by
      have := (div_le_iff₀ hκ).mp (le_trans h2 h3.le)
      linarith
    linarith
  by_cases h0 : R * k m ≤ 2 * kappa
  · refine ⟨0, by omega, ?_⟩
    unfold momShell; simp [h0]
  · push Not at h0
    have hex : ∃ j : ℕ, R * k m ≤ (2 : ℝ) ^ (j + 1) * kappa :=
      ⟨Jmax - 1, by rwa [show Jmax - 1 + 1 = Jmax by omega]⟩
    classical
    let j0 := Nat.find hex
    have hj0_le : R * k m ≤ (2 : ℝ) ^ (j0 + 1) * kappa := Nat.find_spec hex
    have hj0_pos : 1 ≤ j0 := by
      by_contra h
      have hzero : j0 = 0 := by omega
      rw [hzero] at hj0_le; simp at hj0_le; linarith
    have hj0_gt : (2 : ℝ) ^ j0 * kappa < R * k m := by
      have hnot := Nat.find_min hex (show j0 - 1 < j0 by omega)
      push Not at hnot
      rwa [show j0 - 1 + 1 = j0 by omega] at hnot
    have hj0_lt : j0 < Jmax := by
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ Jmax ≤ (2 : ℝ) ^ j0 := pow_le_pow_right₀ (by norm_num) hge
      nlinarith
    refine ⟨j0, hj0_lt, ?_⟩
    unfold momShell
    rw [ite_eq_right (by omega)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hj0_gt, hj0_le⟩

/-- Partition of unity `∑_{j < Jmax} shellProj (momShell R k j) = 1`. -/
theorem sum_shellProj_momShell_eq_one {N : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi) :
    ∑ j ∈ Finset.range (Nat.ceil (R * Real.pi / kappa) + 1), shellProj (momShell R k j) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    obtain ⟨j0, hj0_lt, hj0_mem⟩ := exists_mem_momShell hR (hk a).1 (hk a).2
    rw [Finset.sum_eq_single j0]
    · simp [shellProj, hj0_mem]
    · intro j _ hne
      have hnot : a ∉ momShell R k j := fun hm =>
        Finset.disjoint_left.mp (momShell_disjoint R k hne) hm hj0_mem
      simp [shellProj, hnot]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj0_lt) hnot
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [shellProj, Matrix.diagonal_apply_ne _ hab]

/-- **Dyadic shell cardinality bound (`|J_j| ≤ 9 W 2^j`, Lemma 2.5(iii)):**
From the exact `π / (3 W R)` mode spacing, every shell `momShell R k j` has cardinality at most
`9 * W * 2^j`. -/
theorem momShell_card_le {N : ℕ} {W R : ℝ} (hW : 1 ≤ W) (hR : 0 < R)
    {k : Fin (N + 1) → ℝ}
    (hk_pos : ∀ m : Fin (N + 1), 0 < k m)
    (hk_step : ∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
      Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m)
    (j : ℕ) :
    ((momShell R k j).card : ℝ) ≤ 9 * W * (2 : ℝ) ^ j := by
  have hWR_pos : 0 < 3 * W * R := by positivity
  have hgap : ∀ (a b : Fin (N + 1)), a.val ≤ b.val →
      ((b.val - a.val : ℕ) : ℝ) * (Real.pi / (3 * W * R)) ≤ k b - k a := by
    intro a b hab
    have hind : ∀ t : ℕ, (ht : a.val + t < N + 1) →
        (t : ℝ) * (Real.pi / (3 * W * R)) ≤ k ⟨a.val + t, ht⟩ - k a := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hk_step ⟨a.val + t, by omega⟩ ht
        have hrew : (⟨a.val + (t + 1), ht⟩ : Fin (N + 1)) = ⟨(a.val + t) + 1, ht⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hrew]; push_cast; linarith
    have hlt : a.val + (b.val - a.val) < N + 1 := by have := b.isLt; omega
    have hres := hind (b.val - a.val) hlt
    have hbe : (⟨a.val + (b.val - a.val), hlt⟩ : Fin (N + 1)) = b := Fin.ext (by dsimp; omega)
    rwa [hbe] at hres
  by_cases hemp : (momShell R k j).Nonempty
  · set mMin := (momShell R k j).min' hemp
    set mMax := (momShell R k j).max' hemp
    have hmMin_mem : mMin ∈ momShell R k j := Finset.min'_mem _ hemp
    have hmMax_mem : mMax ∈ momShell R k j := Finset.max'_mem _ hemp
    have hle_minmax : mMin.val ≤ mMax.val := Finset.min'_le _ mMax hmMax_mem
    have hcard_le : (momShell R k j).card ≤ mMax.val - mMin.val + 1 := by
      have himg : (momShell R k j).image Fin.val ⊆ Finset.Icc mMin.val mMax.val := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ m hm, Finset.le_max' _ m hm⟩
      calc (momShell R k j).card
          = ((momShell R k j).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc mMin.val mMax.val).card := Finset.card_le_card himg
        _ = mMax.val - mMin.val + 1 := by rw [Nat.card_Icc]; omega
    have hup : R * k mMax ≤ (2 : ℝ) ^ (j + 1) * kappa := mem_momShell_upper hmMax_mem
    have hlo : 0 < k mMin := hk_pos mMin
    have hdiff_lt : k mMax - k mMin < (2 : ℝ) ^ (j + 1) * kappa / R := by
      have hmax_le : k mMax ≤ (2 : ℝ) ^ (j + 1) * kappa / R := (le_div_iff₀ hR).mpr (by linarith)
      linarith
    have hsp := hgap mMin mMax hle_minmax
    have hspan_lt : ((mMax.val - mMin.val : ℕ) : ℝ) * (Real.pi / (3 * W * R)) <
        (2 : ℝ) ^ (j + 1) * kappa / R := lt_of_le_of_lt hsp hdiff_lt
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hspan_bound : ((mMax.val - mMin.val : ℕ) : ℝ) < 8 * W * (2 : ℝ) ^ j := by
      have hmul : ((mMax.val - mMin.val : ℕ) : ℝ) * Real.pi < (3 * W * R) * ((2 : ℝ) ^ (j + 1) * kappa / R) := by
        have h1 := mul_lt_mul_of_pos_left hspan_lt hWR_pos
        have hl : (3 * W * R) * (((mMax.val - mMin.val : ℕ) : ℝ) * (Real.pi / (3 * W * R))) =
            ((mMax.val - mMin.val : ℕ) : ℝ) * Real.pi := by field_simp [hWR_pos.ne']
        linarith
      have hr : (3 * W * R) * ((2 : ℝ) ^ (j + 1) * kappa / R) = 24 * W * (2 : ℝ) ^ j := by
        unfold kappa; rw [pow_succ]; field_simp [hR.ne']; ring
      rw [hr] at hmul
      have h3le : ((mMax.val - mMin.val : ℕ) : ℝ) * 3 ≤ ((mMax.val - mMin.val : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left hpi3.le (Nat.cast_nonneg _)
      linarith
    have hcard_real : ((momShell R k j).card : ℝ) ≤ ((mMax.val - mMin.val : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_le
    have h1le : (1 : ℝ) ≤ W * (2 : ℝ) ^ j := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Upper bound `modeGamma (betaR R) (k m) ≤ 12 * 2^j / R` for every `m ∈ momShell R k j`. -/
theorem modeGamma_le_on_momShell {N : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin (N + 1) → ℝ}
    {j : ℕ} {m : Fin (N + 1)} (hm_pos : 0 < k m) (hm : m ∈ momShell R k j) :
    modeGamma (betaR R) (k m) ≤ 12 * (2 : ℝ) ^ j / R := by
  have h1 := modeGamma_le_kappaR_div_add hR hm_pos.le
  have hκ4 := (two_lt_kappaR_lt_four hR).2
  have hup := mem_momShell_upper hm
  have hk_le : k m ≤ 8 * (2 : ℝ) ^ j / R := by
    rw [le_div_iff₀ hR]
    unfold kappa at hup; rw [pow_succ] at hup; linarith
  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hκ_le : kappaR R / R ≤ 4 * (2 : ℝ) ^ j / R := by
    rw [div_le_div_iff_of_pos_right hR]; linarith
  have hsum : 4 * (2 : ℝ) ^ j / R + 8 * (2 : ℝ) ^ j / R = 12 * (2 : ℝ) ^ j / R := by ring
  linarith

/-- Lower bound `2^j ≤ R * modeGamma (betaR R) (k m)` for EVERY `R > 0`, `j : ℕ`, `m ∈ momShell R k j`. -/
theorem two_pow_le_R_mul_modeGamma {N : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin (N + 1) → ℝ}
    {j : ℕ} {m : Fin (N + 1)} (hm_pos : 0 < k m) (hm_pi : k m < Real.pi)
    (hm : m ∈ momShell R k j) :
    (2 : ℝ) ^ j ≤ R * modeGamma (betaR R) (k m) := by
  have h2eq : 2 * (betaR R - betaStar (betaR R)) = kappaR R / R := by
    unfold kappaR; field_simp [hR.ne']
  have hκ := two_lt_kappaR_lt_four hR
  have hκ0 : 0 < kappaR R := by linarith [hκ.1]
  have harg : 1 < Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k m / 2) ^ 2 := by
    have hsin : 0 < Real.sin (k m / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    linarith [Real.one_le_cosh (2 * (betaR R - betaStar (betaR R))), sq_pos_of_pos hsin]
  have hg_pos : 0 < modeGamma (betaR R) (k m) := invCosh_pos harg
  have hg_cosh : Real.cosh (modeGamma (betaR R) (k m)) =
      Real.cosh (kappaR R / R) + 2 * Real.sin (k m / 2) ^ 2 := by
    unfold modeGamma; rw [cosh_invCosh harg.le, h2eq]
  have hg_gt_gap : kappaR R / R < modeGamma (betaR R) (k m) := by
    rw [← h2eq]
    exact gamma_gt_of_cosh_eq hg_pos.le (by rw [h2eq]; positivity) hm_pos hm_pi
      (by unfold modeGamma; exact cosh_invCosh harg.le)
  by_cases hj0 : j = 0
  · subst hj0; simp only [pow_zero]
    have h1 : kappaR R < R * modeGamma (betaR R) (k m) := by
      have := mul_lt_mul_of_pos_left hg_gt_gap hR
      rwa [mul_div_cancel₀ _ hR.ne'] at this
    linarith [hκ.1]
  · have hj1 : 1 ≤ j := by omega
    have hlo := mem_momShell_lower hj1 hm
    unfold kappa at hlo
    by_cases hg1 : 1 ≤ modeGamma (betaR R) (k m)
    · have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h2j_lt_R : (2 : ℝ) ^ j < R := by nlinarith
      nlinarith
    · push Not at hg1
      have hch_ub : Real.cosh (modeGamma (betaR R) (k m)) ≤ 1 + modeGamma (betaR R) (k m) ^ 2 :=
        cosh_le_one_add_sq hg_pos.le hg1.le
      have hsin_lb : k m / Real.pi ≤ Real.sin (k m / 2) := by
        have h := two_div_pi_mul_le_sin (by linarith : 0 ≤ k m / 2) (by linarith : k m / 2 ≤ Real.pi / 2)
        have heq : (2 / Real.pi) * (k m / 2) = k m / Real.pi := by field_simp [Real.pi_pos.ne']
        linarith
      have hsq_lb : 2 * (k m / Real.pi) ^ 2 ≤ modeGamma (betaR R) (k m) ^ 2 := by
        have hch1 : 1 ≤ Real.cosh (kappaR R / R) := Real.one_le_cosh _
        have hss : (k m / Real.pi) ^ 2 ≤ Real.sin (k m / 2) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hm_pos.le Real.pi_pos.le) hsin_lb 2
        nlinarith
      have hpi_sq : Real.pi ^ 2 < 18 := by
        have := Real.pi_lt_four; nlinarith [Real.pi_pos]
      have hkm_div3 : (k m / 3) ^ 2 ≤ 2 * (k m / Real.pi) ^ 2 := by
        rw [div_pow, div_pow]
        have h1 : 1 / (9 : ℝ) ≤ 2 / Real.pi ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; linarith
        calc k m ^ 2 / 3 ^ 2 = k m ^ 2 * (1 / 9) := by ring
          _ ≤ k m ^ 2 * (2 / Real.pi ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = 2 * (k m ^ 2 / Real.pi ^ 2) := by ring
      have hg_ge : k m / 3 ≤ modeGamma (betaR R) (k m) :=
        le_of_sq_le_sq (hkm_div3.trans hsq_lb) hg_pos.le
      nlinarith

/-- **Low-energy inclusion `P_1^{low} ≤ P_{J_0}` (Lemma 2.5(iii), eq. `str:BClow`):**
For EVERY `R ≥ 16`, every mode `m` with `R * γ_m ≤ 1.8 * κ` lies in `momShell R k 0`
(`R * k_m ≤ 2 * κ`). -/
theorem lowEnergy_subset_momShell_zero {N : ℕ} {R : ℝ} (hR : 16 ≤ R) {k : Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi) :
    (Finset.univ.filter fun m : Fin (N + 1) =>
      R * modeGamma (betaR R) (k m) ≤ (9 / 5 : ℝ) * kappa) ⊆ momShell R k 0 := by
  intro m hm
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hRpos
  have hγ_le : R * modeGamma (betaR R) (k m) ≤ (9 / 5 : ℝ) * kappa := (Finset.mem_filter.mp hm).2
  unfold momShell; simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hgt
  push Not at hgt
  have h2eq : 2 * (betaR R - betaStar (betaR R)) = kappaR R / R := by
    unfold kappaR; field_simp [hRpos.ne']
  have hκ := two_lt_kappaR_lt_four hRpos
  have harg : 1 < Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k m / 2) ^ 2 := by
    have hsin : 0 < Real.sin (k m / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk m).1]) (by linarith [(hk m).2, Real.pi_pos])
    linarith [Real.one_le_cosh (2 * (betaR R - betaStar (betaR R))), sq_pos_of_pos hsin]
  have hg_pos : 0 < modeGamma (betaR R) (k m) := invCosh_pos harg
  have hg_cosh : Real.cosh (modeGamma (betaR R) (k m)) =
      Real.cosh (kappaR R / R) + 2 * Real.sin (k m / 2) ^ 2 := by
    unfold modeGamma; rw [cosh_invCosh harg.le, h2eq]
  set x : ℝ := (9 / 5 : ℝ) * kappa / R
  have hx_eq : x = (36 / 5 : ℝ) / R := by dsimp only [x]; unfold kappa; ring
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hx_le : x ≤ 9 / 20 := by rw [hx_eq, div_le_iff₀ hRpos]; linarith
  have hg_le_x : modeGamma (betaR R) (k m) ≤ x := (le_div_iff₀ hRpos).mpr (by linarith)
  have hch_g_le_x : Real.cosh (modeGamma (betaR R) (k m)) ≤ Real.cosh x := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hg_pos.le, abs_of_nonneg hx0]; exact hg_le_x
  have hch_x_ub : Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 12 :=
    cosh_le_quad_quartic hx0 (by linarith)
  have hch_x_num : Real.cosh x ≤ 1 + 27 / R ^ 2 := by
    have hsq_eq : x ^ 2 = (1296 / 25 : ℝ) / R ^ 2 := by rw [hx_eq, div_pow]; norm_num
    have h4_le : x ^ 4 / 12 ≤ (81 / 400 : ℝ) * x ^ 2 / 12 := by
      have hxsq : x ^ 2 ≤ 81 / 400 := by nlinarith
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg x]
    rw [hsq_eq] at h4_le hch_x_ub
    have hcomb : ((1296 / 25 : ℝ) / R ^ 2) / 2 + (81 / 400 : ℝ) * ((1296 / 25 : ℝ) / R ^ 2) / 12 ≤
        27 / R ^ 2 := by
      have : ((1296 / 25 : ℝ) / R ^ 2) / 2 + (81 / 400 : ℝ) * ((1296 / 25 : ℝ) / R ^ 2) / 12 =
          (267948 / 10000 : ℝ) / R ^ 2 := by ring
      rw [this, div_le_div_iff_of_pos_right hR2]; norm_num
    linarith
  have hch_κ : 1 + 2 / R ^ 2 ≤ Real.cosh (kappaR R / R) := by
    have hκ0 : 0 ≤ kappaR R := by linarith [hκ.1]
    have h1 := one_add_sq_div_two_le_cosh (div_nonneg hκ0 hRpos.le)
    have h2 : 2 / R ^ 2 ≤ (kappaR R / R) ^ 2 / 2 := by
      rw [div_pow, div_div, div_le_div_iff₀ hR2 (by positivity)]
      have hκ2 : 4 ≤ kappaR R ^ 2 := by nlinarith [hκ.1]
      nlinarith
    linarith
  by_cases hkm : k m ≤ Real.pi / 2
  · set t : ℝ := k m / 2
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [(hk m).1]
    have ht_ub : t ≤ Real.pi / 4 := by dsimp [t]; linarith
    have hpi4_sq : t ^ 2 ≤ 2 / 3 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith
    have hsin_lb : (8 / 9 : ℝ) * t ≤ Real.sin t := by
      have h1 := sub_cube_div_six_le_sin ht0
      have h2 : t ^ 3 / 6 ≤ (1 / 9 : ℝ) * t := by nlinarith
      linarith
    have h2sin_lb : 25.2 / R ^ 2 ≤ 2 * Real.sin (k m / 2) ^ 2 := by
      have hsq : ((8 / 9 : ℝ) * t) ^ 2 ≤ Real.sin t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      have ht_lo : 4 / R < t := by
        dsimp [t]; unfold kappa at hgt
        rw [div_lt_iff₀ hRpos]; linarith
      have ht2_lo : 16 / R ^ 2 ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) ht_lo.le 2
        rw [div_pow] at h1; norm_num at h1; exact h1
      have hcoef : (25.2 : ℝ) / R ^ 2 ≤ 2 * (64 / 81 : ℝ) * (16 / R ^ 2) := by
        have : 2 * (64 / 81 : ℝ) * (16 / R ^ 2) = (2048 / 81 : ℝ) / R ^ 2 := by ring
        rw [this, div_le_div_iff_of_pos_right hR2]; norm_num
      dsimp only [t] at hsq ht2_lo
      nlinarith
    have hsum_eq : 2 / R ^ 2 + 25.2 / R ^ 2 = 27.2 / R ^ 2 := by ring
    have hlt27 : 27 / R ^ 2 < 27.2 / R ^ 2 := div_lt_div_of_pos_right (by norm_num) hR2
    linarith
  · push Not at hkm
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (k m / 2) := by
      by_cases h1 : k m / 2 ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 (by linarith)
      · linarith [(hk m).2]
    have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have h2sin_ge1 : 1 ≤ 2 * Real.sin (k m / 2) ^ 2 := by
      have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin (k m / 2) ^ 2 := by
        rw [← hsin4]; exact pow_le_pow_left₀ (by rw [hsin4]; positivity) hsin_ge 2
      have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have h2R2 : 0 < 2 / R ^ 2 := by positivity
    have hlt1 : 27 / R ^ 2 < 1 := by
      rw [div_lt_one hR2]; nlinarith
    linarith

/-! ### Section 4: Unconditional Eq. `(str:Sshell)` on `reflStilde N w x` -/

/-- Trigonometric eigenvalue-gap lower bound for separated Robin momenta:
if `0 < kn < km / 2` and `km < π`, then
`km ^ 2 / (2 * π ^ 2) ≤ 2 * sin (km / 2) ^ 2 - 2 * sin (kn / 2) ^ 2`. -/
theorem robin_eigval_gap_ge {km kn : ℝ} (hkn0 : 0 < kn) (hsep : 2 * kn < km) (hmpi : km < Real.pi) :
    km ^ 2 / (2 * Real.pi ^ 2) ≤ 2 * Real.sin (km / 2) ^ 2 - 2 * Real.sin (kn / 2) ^ 2 := by
  have hkm0 : 0 < km := by linarith
  have hident : 2 * Real.sin (km / 2) ^ 2 - 2 * Real.sin (kn / 2) ^ 2 =
      2 * Real.sin ((km + kn) / 2) * Real.sin ((km - kn) / 2) := by
    have hc1 : Real.cos km = 1 - 2 * Real.sin (km / 2) ^ 2 := by
      have h := Real.cos_two_mul (km / 2)
      have hs := Real.sin_sq_add_cos_sq (km / 2)
      have h2m : 2 * (km / 2) = km := by ring
      rw [h2m] at h; linarith
    have hc2 : Real.cos kn = 1 - 2 * Real.sin (kn / 2) ^ 2 := by
      have h := Real.cos_two_mul (kn / 2)
      have hs := Real.sin_sq_add_cos_sq (kn / 2)
      have h2n : 2 * (kn / 2) = kn := by ring
      rw [h2n] at h; linarith
    have hprod : Real.cos kn - Real.cos km =
        2 * Real.sin ((km + kn) / 2) * Real.sin ((km - kn) / 2) := by
      have ha : kn = (km + kn) / 2 - (km - kn) / 2 := by ring
      have hb : km = (km + kn) / 2 + (km - kn) / 2 := by ring
      conv_lhs => rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    linarith
  rw [hident]
  have hminus_ge : km / (2 * Real.pi) ≤ Real.sin ((km - kn) / 2) := by
    have h1 := two_div_pi_mul_le_sin (x := (km - kn) / 2) (by linarith) (by linarith)
    have h2 : km / (2 * Real.pi) ≤ (2 / Real.pi) * ((km - kn) / 2) := by
      have hr : (2 / Real.pi) * ((km - kn) / 2) = (km - kn) / Real.pi := by
        field_simp [Real.pi_pos.ne']
      rw [hr, div_le_div_iff₀ (by positivity) Real.pi_pos]
      nlinarith [Real.pi_pos]
    exact h2.trans h1
  have hplus_ge : km / (2 * Real.pi) ≤ Real.sin ((km + kn) / 2) := by
    by_cases hle : (km + kn) / 2 ≤ Real.pi / 2
    · have h1 := two_div_pi_mul_le_sin (x := (km + kn) / 2) (by linarith) hle
      have h2 : km / (2 * Real.pi) ≤ (2 / Real.pi) * ((km + kn) / 2) := by
        have hr : (2 / Real.pi) * ((km + kn) / 2) = (km + kn) / Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [hr, div_le_div_iff₀ (by positivity) Real.pi_pos]
        nlinarith [Real.pi_pos]
      exact h2.trans h1
    · push Not at hle
      rw [← Real.sin_pi_sub]
      have hlt : Real.pi / 4 < Real.pi - (km + kn) / 2 := by linarith
      have h1 := two_div_pi_mul_le_sin (x := Real.pi - (km + kn) / 2)
        (by linarith [Real.pi_pos]) (by linarith)
      have h2 : km / (2 * Real.pi) ≤ (2 / Real.pi) * (Real.pi - (km + kn) / 2) := by
        have h3 : 1 / 2 ≤ (2 / Real.pi) * (Real.pi - (km + kn) / 2) := by
          have : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_pos.ne']; ring
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos]
        have h4 : km / (2 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact h4.trans h3
      exact h2.trans h1
  have hpos : 0 ≤ km / (2 * Real.pi) := by positivity
  calc km ^ 2 / (2 * Real.pi ^ 2)
      = 2 * (km / (2 * Real.pi)) * (km / (2 * Real.pi)) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi]
    _ ≤ 2 * Real.sin ((km + kn) / 2) * Real.sin ((km - kn) / 2) := by
        have hmul := mul_le_mul hplus_ge hminus_ge hpos (le_trans hpos hplus_ge)
        linarith

/-- **Unconditional eq. `(str:Sshell)` (Lemma 2.5(iii)):**
For ANY `W ≥ 1`, `R > 0`, `1 ≤ x ≤ N`, any orthonormal Robin eigenbasis `(k, w)` with spacing
`≥ π / (3 W R)` and eigenvector bounds `|w_m(j)| ≤ 2 / √(W R)`, `|w_m(j) - w_m(j-1)| ≤ 2 k_m / √(W R)`,
and ALL momentum shells `j, ℓ : ℕ` and vectors `v : Fin (N + 1) → ℝ`:
`l2Norm ((shellProj (J ℓ) * reflStilde N w x * shellProj (J j)).mulVec v) ≤
  270 * (min (2^j) (2^ℓ) / max (2^j) (2^ℓ))^(1/2) * l2Norm v`. -/
theorem reflStilde_shell_opNorm_le {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    {W R r0 rN : ℝ} (hW : 1 ≤ W) (hR : 0 < R)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hk_step : ∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
      Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m)
    (hw_eig : ∀ m : Fin (N + 1),
      (robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    (hw_linf : ∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R))
    (hw_diff : ∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
      |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
        2 * k m / Real.sqrt (W * R))
    (j ℓ : ℕ) (v : Fin (N + 1) → ℝ) :
    l2Norm ((shellProj (momShell R k ℓ) * reflStilde N w x * shellProj (momShell R k j)).mulVec v) ≤
      270 * (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) *
        l2Norm v := by
  set S := reflStilde N w x
  have hS_symm : Sᵀ = S := by
    ext m n; simp only [S, reflStilde, Matrix.transpose_apply, Matrix.of_apply]
    have hsg : (sgnMat N x)ᵀ = sgnMat N x := by unfold sgnMat; simp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsg, dotProduct_comm]
  have hS_orth : Sᵀ * S = 1 := reflStilde_orth hw_ortho x
  -- Helper for `hsNorm (P_a S P_b)` when `a ≥ b + 2`:
  have hfar : ∀ a b : ℕ, b + 2 ≤ a →
      hsNorm (shellProj (momShell R k a) * S * shellProj (momShell R k b)) ≤
        270 * ((2 : ℝ) ^ b / (2 : ℝ) ^ a) ^ (1 / 2 : ℝ) := by
    intro a b hab
    have hWR_pos : 0 < W * R := by positivity
    have hentry : ∀ m ∈ momShell R k a, ∀ n ∈ momShell R k b,
        |S m n| ≤ 30 / (W * (2 : ℝ) ^ a) := by
      intro m hm n hn
      have ha1 : 1 ≤ a := by omega
      have hlo_m : (2 : ℝ) ^ a * kappa < R * k m := mem_momShell_lower ha1 hm
      have hup_n : R * k n ≤ (2 : ℝ) ^ (b + 1) * kappa := mem_momShell_upper hn
      have hpow_le : (2 : ℝ) ^ (b + 2) ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hab
      have hsep : 2 * k n < k m := by
        have h1 : 2 * (R * k n) ≤ (2 : ℝ) ^ (b + 2) * kappa := by
          rw [pow_succ]; linarith
        have hκ : (0 : ℝ) < kappa := by unfold kappa; norm_num
        have h2 : 2 * (R * k n) < R * k m := lt_of_le_of_lt h1 (lt_of_le_of_lt (by nlinarith) hlo_m)
        nlinarith
      have hgap := robin_eigval_gap_ge (hk n).1 hsep (hk m).2
      have hgap_pos : 0 < 2 * Real.sin (k m / 2) ^ 2 - 2 * Real.sin (k n / 2) ^ 2 :=
        lt_of_lt_of_le (by have := (hk m).1; positivity) hgap
      set L := robinLaplacian N r0 rN
      have hL_symm : Lᵀ = L := robinLaplacian_isSymm N r0 rN
      set fx : Fin (N + 1) := ⟨x, by omega⟩
      set fxm : Fin (N + 1) := ⟨x - 1, by omega⟩
      have hcomm_entry : (2 * Real.sin (k m / 2) ^ 2 - 2 * Real.sin (k n / 2) ^ 2) * S m n =
          (w m fx - w m fxm) * w n fxm - w m fxm * (w n fx - w n fxm) := by
        have h1 : (2 * Real.sin (k m / 2) ^ 2) * S m n =
            dotProduct (w m) ((L * sgnMat N x).mulVec (w n)) := by
          dsimp only [S, reflStilde]; simp only [Matrix.of_apply]
          conv_rhs =>
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              hL_symm, hw_eig m, smul_dotProduct, smul_eq_mul]
        have h2 : (2 * Real.sin (k n / 2) ^ 2) * S m n =
            dotProduct (w m) ((sgnMat N x * L).mulVec (w n)) := by
          dsimp only [S, reflStilde]; simp only [Matrix.of_apply]
          conv_rhs =>
            rw [← Matrix.mulVec_mulVec, hw_eig n, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have h3 : (2 * Real.sin (k m / 2) ^ 2 - 2 * Real.sin (k n / 2) ^ 2) * S m n =
            dotProduct (w m) ((L * sgnMat N x - sgnMat N x * L).mulVec (w n)) := by
          rw [sub_mul, h1, h2, Matrix.sub_mulVec, dotProduct_sub]
        rw [h3, robinLaplacian_comm_sgnMat N x r0 rN hx1 hxN]
        have hrank : ∀ u v' : Fin (N + 1) → ℝ,
            dotProduct (w m) ((rankOne u v').mulVec (w n)) = dotProduct (w m) u * dotProduct v' (w n) := by
          intro u v'
          simp only [rankOne, Matrix.mulVec, dotProduct, Matrix.of_apply]
          calc ∑ i : Fin (N + 1), w m i * ∑ l : Fin (N + 1), u i * v' l * w n l
              = ∑ i : Fin (N + 1), (w m i * u i) * ∑ l : Fin (N + 1), v' l * w n l := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
            _ = (∑ i : Fin (N + 1), w m i * u i) * ∑ l : Fin (N + 1), v' l * w n l := by
                rw [Finset.sum_mul]
        rw [Matrix.sub_mulVec, dotProduct_sub, hrank, hrank]
        have hdot_fx : ∀ u : Fin (N + 1) → ℝ,
            dotProduct u (fun i : Fin (N + 1) => if i.val = x then (1 : ℝ) else 0) = u fx := fun u => by
          rw [dotProduct, Finset.sum_eq_single fx]
          · simp [fx]
          · intro i _ hi
            have hne : i.val ≠ x := fun h => hi (Fin.ext h)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hdot_fxm : ∀ u : Fin (N + 1) → ℝ,
            dotProduct u (fun i : Fin (N + 1) => if i.val = x - 1 then (1 : ℝ) else 0) = u fxm := fun u => by
          rw [dotProduct, Finset.sum_eq_single fxm]
          · simp [fxm]
          · intro i _ hi
            have hne : i.val ≠ x - 1 := fun h => hi (Fin.ext h)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [dotProduct_sub, hdot_fx, hdot_fxm, dotProduct_comm _ (w n), hdot_fxm,
          dotProduct_comm _ (w n), dotProduct_sub, hdot_fx, hdot_fxm]
      have hnum : |((w m fx - w m fxm) * w n fxm - w m fxm * (w n fx - w n fxm))| ≤
          6 * k m / (W * R) := by
        have hdm : |w m fx - w m fxm| ≤ 2 * k m / Real.sqrt (W * R) := hw_diff m fx hx1
        have hdn : |w n fx - w n fxm| ≤ 2 * k n / Real.sqrt (W * R) := hw_diff n fx hx1
        have hdn' : |w n fx - w n fxm| ≤ k m / Real.sqrt (W * R) :=
          hdn.trans (div_le_div_of_nonneg_right hsep.le (Real.sqrt_nonneg _))
        have hmn := hw_linf n fxm
        have hmm := hw_linf m fxm
        have hsq : Real.sqrt (W * R) * Real.sqrt (W * R) = W * R := Real.mul_self_sqrt hWR_pos.le
        have h1 : |(w m fx - w m fxm) * w n fxm| ≤ 4 * k m / (W * R) := by
          rw [abs_mul]
          calc |w m fx - w m fxm| * |w n fxm|
              ≤ (2 * k m / Real.sqrt (W * R)) * (2 / Real.sqrt (W * R)) :=
                mul_le_mul hdm hmn (abs_nonneg _) (by have := (hk m).1; positivity)
            _ = 4 * k m / (Real.sqrt (W * R) * Real.sqrt (W * R)) := by ring
            _ = 4 * k m / (W * R) := by rw [hsq]
        have h2 : |w m fxm * (w n fx - w n fxm)| ≤ 2 * k m / (W * R) := by
          rw [abs_mul]
          calc |w m fxm| * |w n fx - w n fxm|
              ≤ (2 / Real.sqrt (W * R)) * (k m / Real.sqrt (W * R)) :=
                mul_le_mul hmm hdn' (abs_nonneg _) (by positivity)
            _ = 2 * k m / (Real.sqrt (W * R) * Real.sqrt (W * R)) := by ring
            _ = 2 * k m / (W * R) := by rw [hsq]
        calc |(w m fx - w m fxm) * w n fxm - w m fxm * (w n fx - w n fxm)|
            ≤ |(w m fx - w m fxm) * w n fxm| + |w m fxm * (w n fx - w n fxm)| := abs_sub _ _
          _ ≤ 4 * k m / (W * R) + 2 * k m / (W * R) := add_le_add h1 h2
          _ = 6 * k m / (W * R) := by ring
      have hkm0 : 0 < k m := (hk m).1
      have hprod : (k m ^ 2 / (2 * Real.pi ^ 2)) * |S m n| ≤ 6 * k m / (W * R) := by
        calc (k m ^ 2 / (2 * Real.pi ^ 2)) * |S m n|
            ≤ (2 * Real.sin (k m / 2) ^ 2 - 2 * Real.sin (k n / 2) ^ 2) * |S m n| :=
              mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
          _ = |(2 * Real.sin (k m / 2) ^ 2 - 2 * Real.sin (k n / 2) ^ 2) * S m n| := by
              rw [abs_mul, abs_of_pos hgap_pos]
          _ = |(w m fx - w m fxm) * w n fxm - w m fxm * (w n fx - w n fxm)| := by rw [hcomm_entry]
          _ ≤ 6 * k m / (W * R) := hnum
      have hpi2 : Real.pi ^ 2 ≤ 10 := by
        have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
      have h1 : |S m n| ≤ 12 * Real.pi ^ 2 / (W * (R * k m)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * Real.pi ^ 2 * (W * R) by positivity)
        have hl : 2 * Real.pi ^ 2 * (W * R) * (k m ^ 2 / (2 * Real.pi ^ 2) * |S m n|) =
            k m * (|S m n| * (W * (R * k m))) := by
          field_simp [Real.pi_pos.ne']
        have hr : 2 * Real.pi ^ 2 * (W * R) * (6 * k m / (W * R)) =
            k m * (12 * Real.pi ^ 2) := by
          field_simp [hWR_pos.ne']; ring
        rw [hl, hr] at hmul
        exact le_of_mul_le_mul_left hmul hkm0
      have h2 : 12 * Real.pi ^ 2 / (W * (R * k m)) ≤ 30 / (W * (2 : ℝ) ^ a) := by
        unfold kappa at hlo_m
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 12 * Real.pi ^ 2 ≤ 120 := by linarith
        have h4 : 120 * (W * (2 : ℝ) ^ a) ≤ 30 * (W * (R * k m)) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ W * (2 : ℝ) ^ a by positivity]
      exact h1.trans h2
    have hcard_a : ((momShell R k a).card : ℝ) ≤ 9 * W * (2 : ℝ) ^ a :=
      momShell_card_le hW hR (fun m => (hk m).1) hk_step a
    have hcard_b : ((momShell R k b).card : ℝ) ≤ 9 * W * (2 : ℝ) ^ b :=
      momShell_card_le hW hR (fun m => (hk m).1) hk_step b
    have hsq_bound : hsNormSq (shellProj (momShell R k a) * S * shellProj (momShell R k b)) ≤
        (270 * ((2 : ℝ) ^ b / (2 : ℝ) ^ a) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hsum_eq : hsNormSq (shellProj (momShell R k a) * S * shellProj (momShell R k b)) =
          ∑ m ∈ momShell R k a, ∑ n ∈ momShell R k b, S m n ^ 2 := by
        unfold hsNormSq
        have hrow : ∀ m : Fin (N + 1),
            ∑ n : Fin (N + 1), (shellProj (momShell R k a) * S * shellProj (momShell R k b)) m n ^ 2 =
            if m ∈ momShell R k a then ∑ n ∈ momShell R k b, S m n ^ 2 else 0 := fun m => by
          by_cases hm : m ∈ momShell R k a
          · rw [ite_eq_left hm]
            have hcol : ∀ n : Fin (N + 1),
                (shellProj (momShell R k a) * S * shellProj (momShell R k b)) m n ^ 2 =
                if n ∈ momShell R k b then S m n ^ 2 else 0 := fun n => by
              by_cases hn : n ∈ momShell R k b <;>
                simp [shellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hm, hn]
            simp_rw [hcol, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr (by ext n; simp) fun _ _ => rfl
          · rw [ite_eq_right hm]
            refine Finset.sum_eq_zero fun n _ => ?_
            simp [shellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hm]
        simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr (by ext m; simp) fun _ _ => rfl
      rw [hsum_eq]
      have hsum_le : ∑ m ∈ momShell R k a, ∑ n ∈ momShell R k b, S m n ^ 2 ≤
          ((momShell R k a).card : ℝ) * ((momShell R k b).card : ℝ) * (30 / (W * (2 : ℝ) ^ a)) ^ 2 := by
        calc ∑ m ∈ momShell R k a, ∑ n ∈ momShell R k b, S m n ^ 2
            ≤ ∑ _m ∈ momShell R k a, ∑ _n ∈ momShell R k b, (30 / (W * (2 : ℝ) ^ a)) ^ 2 := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
              rw [← sq_abs (S m n)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hentry m hm n hn) 2
          _ = ((momShell R k a).card : ℝ) * ((momShell R k b).card : ℝ) * (30 / (W * (2 : ℝ) ^ a)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hpow_half : (((2 : ℝ) ^ b / (2 : ℝ) ^ a) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ b / (2 : ℝ) ^ a := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ b / (2 : ℝ) ^ a) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hrhs_eq : (270 * ((2 : ℝ) ^ b / (2 : ℝ) ^ a) ^ (1 / 2 : ℝ)) ^ 2 =
          72900 * ((2 : ℝ) ^ b / (2 : ℝ) ^ a) := by
        rw [mul_pow, hpow_half]; norm_num
      rw [hrhs_eq]
      calc ∑ m ∈ momShell R k a, ∑ n ∈ momShell R k b, S m n ^ 2
          ≤ ((momShell R k a).card : ℝ) * ((momShell R k b).card : ℝ) * (30 / (W * (2 : ℝ) ^ a)) ^ 2 := hsum_le
        _ ≤ (9 * W * (2 : ℝ) ^ a) * (9 * W * (2 : ℝ) ^ b) * (30 / (W * (2 : ℝ) ^ a)) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul hcard_a hcard_b (Nat.cast_nonneg _) (by positivity)
        _ = 72900 * ((2 : ℝ) ^ b / (2 : ℝ) ^ a) := by
            have hW0 : W ≠ 0 := by linarith
            have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
            field_simp [hW0, h2a]; ring
    exact le_of_sq_le_sq (by rw [hsNorm_sq]; exact hsq_bound) (by positivity)
  by_cases h1 : j + 2 ≤ ℓ
  · have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [min_eq_left hle, max_eq_right hle]
    exact (l2Norm_mulVec_le_hsNorm _ v).trans (mul_le_mul_of_nonneg_right (hfar ℓ j h1) (l2Norm_nonneg v))
  · by_cases h2 : ℓ + 2 ≤ j
    · have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [min_eq_right hle, max_eq_left hle]
      have htr : (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))ᵀ =
          shellProj (momShell R k j) * S * shellProj (momShell R k ℓ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, shellProj_isSymm, shellProj_isSymm, hS_symm,
          Matrix.mul_assoc]
      have hhs : hsNorm (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)) =
          hsNorm (shellProj (momShell R k j) * S * shellProj (momShell R k ℓ)) := by
        rw [← hsNorm_transpose, htr]
      exact (l2Norm_mulVec_le_hsNorm _ v).trans
        (by rw [hhs]; exact mul_le_mul_of_nonneg_right (hfar j ℓ h2) (l2Norm_nonneg v))
    · have hnorm_le1 : l2Norm ((shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)).mulVec v) ≤
          l2Norm v := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        calc l2Norm ((shellProj (momShell R k ℓ)).mulVec (S.mulVec ((shellProj (momShell R k j)).mulVec v)))
            ≤ l2Norm (S.mulVec ((shellProj (momShell R k j)).mulVec v)) := l2Norm_shellProj_le _ _
          _ = l2Norm ((shellProj (momShell R k j)).mulVec v) := l2Norm_mulVec_of_orth hS_orth _
          _ ≤ l2Norm v := l2Norm_shellProj_le _ _
      have hratio : (1 / 2 : ℝ) ≤ min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) := by
        rcases le_total j ℓ with hjℓ | hℓj
        · have hdiff : ℓ ≤ j + 1 := by omega
          have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hjℓ
          rw [min_eq_left hle, max_eq_right hle, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) hdiff
          rw [pow_succ] at this; linarith
        · have hdiff : j ≤ ℓ + 1 := by omega
          have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hℓj
          rw [min_eq_right hle, max_eq_left hle, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) hdiff
          rw [pow_succ] at this; linarith
      have hsqrt_ge : (1 / 2 : ℝ) ≤
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) := by
        have h1 : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ≤
            (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hratio (by norm_num)
        have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
            rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_sq_le_sq (by rw [hsq]; norm_num) (by positivity)
        exact h2.trans h1
      have hcoef : (1 : ℝ) ≤ 270 *
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) := by
        linarith
      calc l2Norm ((shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)).mulVec v)
          ≤ 1 * l2Norm v := by simpa using hnorm_le1
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (l2Norm_nonneg v)

/-! ### Section 5: Eqs. `(str:Kshell)`, `(str:Cshell)`, `(str:BClow)` & Even One-Particle Shell Bound -/

/-- Real-power single-fermion decay matrix `B₁^t = diag(exp(-t γ_m))`. -/
noncomputable def matB1Pow (N : ℕ) (β : ℝ) (k : Fin (N + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun m => Real.exp (-t * modeGamma β (k m))

/-- Inverse-quarter-root energy matrix `H₁^{-1/4} = diag((R γ_m)^{-1/4})`. -/
noncomputable def matH1NegQuarter (N : ℕ) (R : ℝ) (k : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun m => (R * modeGamma (betaR R) (k m)) ^ (-1 / 4 : ℝ)

/-- **Eq. `(str:Kshell)` (Lemma 2.5(iii)):**
From the two-particle Hilbert–Schmidt bound `(str:Khs)` for all `m ≥ 1`, derives the shell
Hilbert–Schmidt and operator-norm bounds for `B₁^{n/2} K P_{J_ℓ}` for all `n ≥ 1` and `ℓ : ℕ`. -/
theorem reflK_shell_hs_and_opNorm_le {N : ℕ} {R C_K : ℝ} (hR : 1 ≤ R) (hCK : 0 ≤ C_K)
    {k : Fin (N + 1) → ℝ} (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hKhs : ∀ m : ℕ, 1 ≤ m →
      hsNormSq (matB1Pow N (betaR R) k ((m : ℝ) / 2) * K * matB1Pow N (betaR R) k ((m : ℝ) / 2)) ≤
        C_K * (max (R / (m : ℝ)) 1) ^ (1 / 4 : ℝ) * Real.exp (-(2 * kappaR R * (m : ℝ) / R)))
    {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    let C_Ks := Real.sqrt (2 * Real.exp 12 * C_K)
    hsNorm (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)) ≤
      C_Ks * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) ∧
    ∀ v : Fin (N + 1) → ℝ,
      l2Norm ((matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)).mulVec v) ≤
        C_Ks * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
  intro C_Ks
  have hRpos : 0 < R := by linarith
  have hκ := two_lt_kappaR_lt_four hRpos
  have hκ0 : 0 < kappaR R := by linarith [hκ.1]
  have h2eq : 2 * (betaR R - betaStar (betaR R)) = kappaR R / R := by
    unfold kappaR; field_simp [hRpos.ne']
  have hγ_gt : ∀ m : Fin (N + 1), kappaR R / R < modeGamma (betaR R) (k m) := fun m => by
    have harg : 1 < Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k m / 2) ^ 2 := by
      have hsin : 0 < Real.sin (k m / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk m).1]) (by linarith [(hk m).2, Real.pi_pos])
      linarith [Real.one_le_cosh (2 * (betaR R - betaStar (betaR R))), sq_pos_of_pos hsin]
    rw [← h2eq]
    exact gamma_gt_of_cosh_eq (invCosh_pos harg).le (by rw [h2eq]; positivity) (hk m).1 (hk m).2
      (by unfold modeGamma; exact cosh_invCosh harg.le)
  have hγ_pos : ∀ m : Fin (N + 1), 0 < modeGamma (betaR R) (k m) := fun m =>
    lt_trans (by positivity) (hγ_gt m)
  set mℓ : ℕ := max 1 (Nat.floor (R / (2 : ℝ) ^ ℓ))
  have hmℓ_ge1 : 1 ≤ mℓ := le_max_left 1 _
  have hmℓ_pos : (0 : ℝ) < (mℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmℓ_γ : ∀ b ∈ momShell R k ℓ, (mℓ : ℝ) * modeGamma (betaR R) (k b) ≤ 12 := by
    intro b hb
    by_cases hRlt : R < (2 : ℝ) ^ ℓ
    · have hfl : Nat.floor (R / (2 : ℝ) ^ ℓ) = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr hRlt)
      have hm1 : mℓ = 1 := by simp [mℓ, hfl]
      rw [hm1, Nat.cast_one, one_mul]
      have h1 := modeGamma_le_kappaR_div_add hRpos (hk b).1.le
      have h2 : kappaR R / R ≤ 4 := by rw [div_le_iff₀ hRpos]; linarith [hκ.2]
      have h3 : k b < 4 := lt_trans (hk b).2 Real.pi_lt_four
      linarith
    · push Not at hRlt
      have hfl1 : 1 ≤ Nat.floor (R / (2 : ℝ) ^ ℓ) :=
        Nat.le_floor (by simpa using (one_le_div (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).mpr hRlt)
      have hmeq : mℓ = Nat.floor (R / (2 : ℝ) ^ ℓ) := max_eq_right hfl1
      have hm_le : (mℓ : ℝ) ≤ R / (2 : ℝ) ^ ℓ := by
        rw [hmeq]; exact Nat.floor_le (by positivity)
      have hγ_ub := modeGamma_le_on_momShell hRpos (hk b).1 hb
      calc (mℓ : ℝ) * modeGamma (betaR R) (k b)
          ≤ (R / (2 : ℝ) ^ ℓ) * (12 * (2 : ℝ) ^ ℓ / R) :=
            mul_le_mul hm_le hγ_ub (hγ_pos b).le (by positivity)
        _ = 12 := by field_simp [hRpos.ne', (show (2 : ℝ) ^ ℓ ≠ 0 by positivity)]
  have hmℓ_max : max (R / (mℓ : ℝ)) 1 ≤ 2 * (2 : ℝ) ^ ℓ := by
    apply max_le
    · by_cases hRlt : R < (2 : ℝ) ^ ℓ
      · have hm1 : (1 : ℝ) ≤ (mℓ : ℝ) := by exact_mod_cast hmℓ_ge1
        calc R / (mℓ : ℝ) ≤ R / 1 := div_le_div_of_nonneg_left hRpos.le zero_lt_one hm1
          _ = R := div_one R
          _ ≤ 2 * (2 : ℝ) ^ ℓ := by linarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
      · push Not at hRlt
        have hfl1 : 1 ≤ Nat.floor (R / (2 : ℝ) ^ ℓ) :=
          Nat.le_floor (by simpa using (one_le_div (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).mpr hRlt)
        have hmeq : mℓ = Nat.floor (R / (2 : ℝ) ^ ℓ) := max_eq_right hfl1
        have hlt_succ : R / (2 : ℝ) ^ ℓ < (mℓ : ℝ) + 1 := by
          rw [hmeq]; exact Nat.lt_floor_add_one _
        have h1le : (1 : ℝ) ≤ (mℓ : ℝ) := by exact_mod_cast hmℓ_ge1
        have h2m : R / (2 : ℝ) ^ ℓ ≤ 2 * (mℓ : ℝ) := by linarith
        rw [div_le_iff₀ hmℓ_pos]
        have := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).mp h2m
        linarith
    · have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      linarith
  have hhs_shell : hsNormSq (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)) =
      ∑ a : Fin (N + 1), ∑ b ∈ momShell R k ℓ,
        Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 := by
    unfold hsNormSq
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : ∀ b : Fin (N + 1),
        (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)) a b ^ 2 =
        if b ∈ momShell R k ℓ then
          Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 else 0 := fun b => by
      by_cases hb : b ∈ momShell R k ℓ
      · rw [ite_eq_left hb]
        simp only [matB1Pow, shellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hb, ↓reduceIte, mul_one]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1; congr 1; ring
      · rw [ite_eq_right hb]
        simp [matB1Pow, shellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hb]
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr (by ext b; simp) fun _ _ => rfl
  have hhs_full : ∀ m : ℕ,
      hsNormSq (matB1Pow N (betaR R) k ((m : ℝ) / 2) * K * matB1Pow N (betaR R) k ((m : ℝ) / 2)) =
      ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        Real.exp (-((m : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2 := fun m => by
    unfold hsNormSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [matB1Pow, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    calc Real.exp (2 * (-((m : ℝ) / 2) * modeGamma (betaR R) (k a))) * K a b ^ 2 *
          Real.exp (2 * (-((m : ℝ) / 2) * modeGamma (betaR R) (k b)))
        = (Real.exp (2 * (-((m : ℝ) / 2) * modeGamma (betaR R) (k a))) *
           Real.exp (2 * (-((m : ℝ) / 2) * modeGamma (betaR R) (k b)))) * K a b ^ 2 := by ring
      _ = Real.exp (-((m : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2 := by
          rw [← Real.exp_add]; congr 2; ring
  have hsq_le : hsNormSq (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)) ≤
      2 * Real.exp 12 * C_K *
        ((max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / R)) := by
    rw [hhs_shell]
    by_cases hmn : mℓ ≤ n
    · have hterm : ∀ a : Fin (N + 1), ∀ b ∈ momShell R k ℓ,
          Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 ≤
          Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
            (Real.exp (-((mℓ : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) := by
        intro a b hb
        have h1 : (mℓ : ℝ) * modeGamma (betaR R) (k b) ≤ 12 := hmℓ_γ b hb
        have h2 : ((n : ℝ) - (mℓ : ℝ)) * (kappaR R / R) ≤
            ((n : ℝ) - (mℓ : ℝ)) * modeGamma (betaR R) (k a) :=
          mul_le_mul_of_nonneg_left (hγ_gt a).le (sub_nonneg.mpr (Nat.cast_le.mpr hmn))
        have hexp_le : Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) ≤
            Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
              Real.exp (-((mℓ : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hrew : ((n : ℝ) - (mℓ : ℝ)) * (kappaR R / R) = ((n : ℝ) - (mℓ : ℝ)) * kappaR R / R := by ring
          linarith
        calc Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
            ≤ (Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
                Real.exp (-((mℓ : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b))))) *
                K a b ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
          _ = _ := by ring
      have hsum1 : ∑ a : Fin (N + 1), ∑ b ∈ momShell R k ℓ,
            Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 ≤
          Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
            hsNormSq (matB1Pow N (betaR R) k ((mℓ : ℝ) / 2) * K * matB1Pow N (betaR R) k ((mℓ : ℝ) / 2)) := by
        rw [hhs_full mℓ, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        calc ∑ b ∈ momShell R k ℓ, Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
            ≤ ∑ b ∈ momShell R k ℓ,
                Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
                  (Real.exp (-((mℓ : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) :=
              Finset.sum_le_sum fun b hb => hterm a b hb
          _ ≤ ∑ b : Fin (N + 1),
                Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
                  (Real.exp (-((mℓ : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      have hK := hKhs mℓ hmℓ_ge1
      have hpow2 : (max (R / (mℓ : ℝ)) 1) ^ (1 / 4 : ℝ) ≤ 2 * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) := by
        calc (max (R / (mℓ : ℝ)) 1) ^ (1 / 4 : ℝ)
            ≤ (2 * (2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hmℓ_max (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) := by
              have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              exact mul_le_mul_of_nonneg_right h214 (by positivity)
      have hexp_comb : Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
          Real.exp (-(2 * kappaR R * (mℓ : ℝ) / R)) ≤ Real.exp (-(kappaR R * (n : ℝ) / R)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpos : 0 ≤ kappaR R * (mℓ : ℝ) / R := by positivity
        have heq : -(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R) + -(2 * kappaR R * (mℓ : ℝ) / R) =
            -(kappaR R * (n : ℝ) / R) - kappaR R * (mℓ : ℝ) / R := by ring
        linarith
      calc ∑ a : Fin (N + 1), ∑ b ∈ momShell R k ℓ,
              Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
          ≤ Real.exp 12 * Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
              (C_K * (max (R / (mℓ : ℝ)) 1) ^ (1 / 4 : ℝ) * Real.exp (-(2 * kappaR R * (mℓ : ℝ) / R))) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hK (by positivity))
        _ = Real.exp 12 * C_K * (max (R / (mℓ : ℝ)) 1) ^ (1 / 4 : ℝ) *
              (Real.exp (-(((n : ℝ) - (mℓ : ℝ)) * kappaR R / R)) *
                Real.exp (-(2 * kappaR R * (mℓ : ℝ) / R))) := by ring
        _ ≤ Real.exp 12 * C_K * (2 * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) *
              Real.exp (-(kappaR R * (n : ℝ) / R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hexp_comb (by positivity) (by positivity)
        _ = 2 * Real.exp 12 * C_K * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) *
              Real.exp (-(kappaR R * (n : ℝ) / R)) := by ring
        _ ≤ 2 * Real.exp 12 * C_K *
              ((max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) *
              Real.exp (-(kappaR R * (n : ℝ) / R)) := by
            have h1 : ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) ≤
                (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) := by
              linarith [show (0 : ℝ) ≤ (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) by positivity]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    · push Not at hmn
      have hterm : ∀ a : Fin (N + 1), ∀ b ∈ momShell R k ℓ,
          Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 ≤
          Real.exp 12 *
            (Real.exp (-((n : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) := by
        intro a b hb
        have h1 : (n : ℝ) * modeGamma (betaR R) (k b) ≤ 12 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn.le) (hγ_pos b).le).trans (hmℓ_γ b hb)
        have hexp_le : Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) ≤
            Real.exp 12 * Real.exp (-((n : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr; linarith
        calc Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
            ≤ (Real.exp 12 * Real.exp (-((n : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b))))) *
                K a b ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
          _ = _ := by ring
      have hsum1 : ∑ a : Fin (N + 1), ∑ b ∈ momShell R k ℓ,
            Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2 ≤
          Real.exp 12 *
            hsNormSq (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * matB1Pow N (betaR R) k ((n : ℝ) / 2)) := by
        rw [hhs_full n, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        calc ∑ b ∈ momShell R k ℓ, Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
            ≤ ∑ b ∈ momShell R k ℓ,
                Real.exp 12 * (Real.exp (-((n : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) :=
              Finset.sum_le_sum fun b hb => hterm a b hb
          _ ≤ ∑ b : Fin (N + 1),
                Real.exp 12 * (Real.exp (-((n : ℝ) * (modeGamma (betaR R) (k a) + modeGamma (betaR R) (k b)))) * K a b ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      have hK := hKhs n hn
      have hexp2 : Real.exp (-(2 * kappaR R * (n : ℝ) / R)) ≤ Real.exp (-(kappaR R * (n : ℝ) / R)) := by
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ kappaR R * (n : ℝ) / R := by positivity
        have heq : 2 * kappaR R * (n : ℝ) / R = 2 * (kappaR R * (n : ℝ) / R) := by ring
        linarith
      have hA : Real.exp 12 * C_K * (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) ≤
          2 * Real.exp 12 * C_K * ((max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) := by
        have hdiff : 0 ≤ Real.exp 12 * C_K * ((max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + 2 * ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) := by
          positivity
        linarith
      calc ∑ a : Fin (N + 1), ∑ b ∈ momShell R k ℓ,
              Real.exp (-(n : ℝ) * modeGamma (betaR R) (k a)) * K a b ^ 2
          ≤ Real.exp 12 * (C_K * (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) *
              Real.exp (-(2 * kappaR R * (n : ℝ) / R))) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hK (by positivity))
        _ = (Real.exp 12 * C_K * (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ)) *
              Real.exp (-(2 * kappaR R * (n : ℝ) / R)) := by ring
        _ ≤ _ := mul_le_mul hA hexp2 (by positivity) (by positivity)
  have hhs_res : hsNorm (matB1Pow N (betaR R) k ((n : ℝ) / 2) * K * shellProj (momShell R k ℓ)) ≤
      C_Ks * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) := by
    have hsq_rhs : 2 * Real.exp 12 * C_K *
          ((max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / R)) ≤
        (C_Ks * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R)))) ^ 2 := by
      have hC_sq : C_Ks ^ 2 = 2 * Real.exp 12 * C_K := Real.sq_sqrt (by positivity)
      have ha_sq : ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ)) ^ 2 = (max (R / (n : ℝ)) 1) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]; norm_num
      have hb_sq : (((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) ^ 2 = ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]; norm_num
      have he_sq : Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) ^ 2 = Real.exp (-(kappaR R * (n : ℝ) / R)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, mul_pow, hC_sq, he_sq, add_sq, ha_sq, hb_sq]
      have hcross : 0 ≤ 2 * (max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) := by
        positivity
      nlinarith [show (0 : ℝ) ≤ 2 * Real.exp 12 * C_K * Real.exp (-(kappaR R * (n : ℝ) / R)) by positivity]
    exact le_of_sq_le_sq (by rw [hsNorm_sq]; exact hsq_le.trans hsq_rhs) (by positivity)
  exact ⟨hhs_res, fun v => (l2Norm_mulVec_le_hsNorm _ v).trans
    (mul_le_mul_of_nonneg_right hhs_res (l2Norm_nonneg v))⟩

/-- **Eq. `(str:Cshell)` (Lemma 2.5(iii)):**
From `C = (1 - K) * S̃`, `(str:Sshell)`, and `(str:Khs)`, proves for ALL `W ≥ 1`, `R ≥ 1`,
`1 ≤ x ≤ N`, `n ≥ 1`, `j : ℕ`, and `v : Fin (N + 1) → ℝ`:
`l2Norm ((B₁^{n/2} C P_{J_j}) v) ≤ C_Cs * (max(R/n, 1)^{1/8} + (2^j)^{1/8}) * e^{-κ_R n / (2 R)} * l2Norm v`. -/
theorem reflC_shell_opNorm_le {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    {W R r0 rN C_K : ℝ} (hW : 1 ≤ W) (hR : 1 ≤ R) (hCK : 0 ≤ C_K)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hk_step : ∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
      Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m)
    (hw_eig : ∀ m : Fin (N + 1),
      (robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    (hw_linf : ∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R))
    (hw_diff : ∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
      |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
        2 * k m / Real.sqrt (W * R))
    (C K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hCK_rel : C = (1 - K) * reflStilde N w x)
    (hKhs : ∀ m : ℕ, 1 ≤ m →
      hsNormSq (matB1Pow N (betaR R) k ((m : ℝ) / 2) * K * matB1Pow N (betaR R) k ((m : ℝ) / 2)) ≤
        C_K * (max (R / (m : ℝ)) 1) ^ (1 / 4 : ℝ) * Real.exp (-(2 * kappaR R * (m : ℝ) / R)))
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (v : Fin (N + 1) → ℝ) :
    let C_Cs := 1 + 2700 * Real.sqrt (2 * Real.exp 12 * C_K)
    l2Norm ((matB1Pow N (betaR R) k ((n : ℝ) / 2) * C * shellProj (momShell R k j)).mulVec v) ≤
      C_Cs * ((max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
  intro C_Cs
  have hRpos : 0 < R := by linarith
  have hκ0 : 0 < kappaR R := by linarith [(two_lt_kappaR_lt_four hRpos).1]
  set B1 := matB1Pow N (betaR R) k ((n : ℝ) / 2)
  set S := reflStilde N w x
  set Jmax := Nat.ceil (R * Real.pi / kappa) + 1
  set C_Ks := Real.sqrt (2 * Real.exp 12 * C_K)
  set xn : ℝ := max (R / (n : ℝ)) 1
  have hxn18_ge1 : 1 ≤ xn ^ (1 / 8 : ℝ) := Real.one_le_rpow (le_max_right _ _) (by norm_num)
  have hsumP : ∑ ℓ ∈ Finset.range Jmax, shellProj (momShell R k ℓ) = 1 :=
    sum_shellProj_momShell_eq_one hRpos hk
  have hS_orth : Sᵀ * S = 1 := reflStilde_orth hw_ortho x
  have hB1_op : ∀ u : Fin (N + 1) → ℝ,
      l2Norm (B1.mulVec u) ≤ Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm u := fun u => by
    apply l2Norm_mulVec_diag_le _ (Real.exp_pos _).le
    intro m
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h2eq : 2 * (betaR R - betaStar (betaR R)) = kappaR R / R := by
      unfold kappaR; field_simp [hRpos.ne']
    have harg : 1 < Real.cosh (2 * (betaR R - betaStar (betaR R))) + 2 * Real.sin (k m / 2) ^ 2 := by
      have hsin : 0 < Real.sin (k m / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk m).1]) (by linarith [(hk m).2, Real.pi_pos])
      linarith [Real.one_le_cosh (2 * (betaR R - betaStar (betaR R))), sq_pos_of_pos hsin]
    have hgt : kappaR R / R < modeGamma (betaR R) (k m) := by
      rw [← h2eq]
      exact gamma_gt_of_cosh_eq (invCosh_pos harg).le (by rw [h2eq]; positivity) (hk m).1 (hk m).2
        (by unfold modeGamma; exact cosh_invCosh harg.le)
    have hmul := mul_le_mul_of_nonneg_left hgt.le (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    have hl : (n : ℝ) / 2 * (kappaR R / R) = kappaR R * (n : ℝ) / (2 * R) := by ring
    linarith
  have hdecomp : B1 * C * shellProj (momShell R k j) =
      B1 * S * shellProj (momShell R k j) -
      ∑ ℓ ∈ Finset.range Jmax,
        (B1 * K * shellProj (momShell R k ℓ)) *
          (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)) := by
    have hC_sub : C = S - K * S := by rw [hCK_rel, Matrix.sub_mul, Matrix.one_mul]
    rw [hC_sub, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    have hsum_step : ∑ ℓ ∈ Finset.range Jmax,
        (B1 * K * shellProj (momShell R k ℓ)) *
          (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)) =
        B1 * K * (∑ ℓ ∈ Finset.range Jmax, shellProj (momShell R k ℓ)) * S * shellProj (momShell R k j) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (shellProj (momShell R k ℓ)) (shellProj (momShell R k ℓ)),
        shellProj_mul_self]
    rw [hsum_step, hsumP, Matrix.mul_one, Matrix.mul_assoc B1 K S]
  rw [hdecomp, Matrix.sub_mulVec, Matrix.sum_mulVec]
  have htri : l2Norm ((B1 * S * shellProj (momShell R k j)).mulVec v -
        ∑ ℓ ∈ Finset.range Jmax,
          ((B1 * K * shellProj (momShell R k ℓ)) *
            (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v) ≤
      l2Norm ((B1 * S * shellProj (momShell R k j)).mulVec v) +
      ∑ ℓ ∈ Finset.range Jmax,
        l2Norm (((B1 * K * shellProj (momShell R k ℓ)) *
          (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v) :=
    (l2Norm_sub_le _ _).trans (add_le_add le_rfl (l2Norm_sum_le _ _))
  have hterm1 : l2Norm ((B1 * S * shellProj (momShell R k j)).mulVec v) ≤
      Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc l2Norm (B1.mulVec (S.mulVec ((shellProj (momShell R k j)).mulVec v)))
        ≤ Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
            l2Norm (S.mulVec ((shellProj (momShell R k j)).mulVec v)) := hB1_op _
      _ = Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
            l2Norm ((shellProj (momShell R k j)).mulVec v) := by rw [l2Norm_mulVec_of_orth hS_orth]
      _ ≤ Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
            mul_le_mul_of_nonneg_left (l2Norm_shellProj_le _ _) (Real.exp_pos _).le
  have hterm2_each : ∀ ℓ ∈ Finset.range Jmax,
      l2Norm (((B1 * K * shellProj (momShell R k ℓ)) *
        (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v) ≤
      (270 * C_Ks * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
        ((xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)) := by
    intro ℓ _
    rw [← Matrix.mulVec_mulVec]
    have hK_op := (reflK_shell_hs_and_opNorm_le hR hCK hk K hKhs hn ℓ).2
    have hS_op := reflStilde_shell_opNorm_le hx1 hxN hW hRpos hk hk_step hw_eig hw_ortho
      hw_linf hw_diff j ℓ v
    calc l2Norm ((B1 * K * shellProj (momShell R k ℓ)).mulVec
            ((shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)).mulVec v))
        ≤ C_Ks * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
            l2Norm ((shellProj (momShell R k ℓ) * S * shellProj (momShell R k j)).mulVec v) := hK_op _
      _ ≤ C_Ks * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
            (270 * (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) *
              l2Norm v) := mul_le_mul_of_nonneg_left hS_op (by positivity)
      _ = _ := by ring
  have hsum_dyadic : ∑ ℓ ∈ Finset.range Jmax,
        (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
      10 * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) := by
    have hsplit : ∑ ℓ ∈ Finset.range Jmax,
          (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
            (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) =
        xn ^ (1 / 8 : ℝ) * ∑ ℓ ∈ Finset.range Jmax,
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) +
        ∑ ℓ ∈ Finset.range Jmax, ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hs1 : ∑ ℓ ∈ Finset.range Jmax,
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤ 8 :=
      ((summable_dyadic_shell_unweighted j).sum_le_tsum (Finset.range Jmax)
        (fun _ _ => by positivity)).trans (dyadic_shell_unweighted_sum_le j)
    have hs2 : ∑ ℓ ∈ Finset.range Jmax, ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
        10 * ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) :=
      ((summable_dyadic_shell_weighted j).sum_le_tsum (Finset.range Jmax)
        (fun _ _ => by positivity)).trans (dyadic_shell_weighted_sum_le j)
    have h1 : xn ^ (1 / 8 : ℝ) * ∑ ℓ ∈ Finset.range Jmax,
          (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
        10 * xn ^ (1 / 8 : ℝ) := by
      have hnn : 0 ≤ xn ^ (1 / 8 : ℝ) := by positivity
      nlinarith
    linarith
  have hterm2 : ∑ ℓ ∈ Finset.range Jmax,
        l2Norm (((B1 * K * shellProj (momShell R k ℓ)) *
          (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v) ≤
      (2700 * C_Ks) * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
    calc ∑ ℓ ∈ Finset.range Jmax,
            l2Norm (((B1 * K * shellProj (momShell R k ℓ)) *
              (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v)
        ≤ ∑ ℓ ∈ Finset.range Jmax,
            (270 * C_Ks * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
              ((xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
                (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm2_each
      _ = (270 * C_Ks * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
            ∑ ℓ ∈ Finset.range Jmax,
              (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ)) *
                (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (270 * C_Ks * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
            (10 * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_dyadic (mul_nonneg (by positivity) (l2Norm_nonneg v))
      _ = _ := by ring
  have h1le : 1 ≤ xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) := by
    linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) by positivity]
  have hterm1' : Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v ≤
      1 * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
    have hnn : 0 ≤ Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
      mul_nonneg (Real.exp_pos _).le (l2Norm_nonneg v)
    nlinarith
  calc l2Norm ((B1 * S * shellProj (momShell R k j)).mulVec v -
        ∑ ℓ ∈ Finset.range Jmax,
          ((B1 * K * shellProj (momShell R k ℓ)) *
            (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v)
      ≤ l2Norm ((B1 * S * shellProj (momShell R k j)).mulVec v) +
        ∑ ℓ ∈ Finset.range Jmax,
          l2Norm (((B1 * K * shellProj (momShell R k ℓ)) *
            (shellProj (momShell R k ℓ) * S * shellProj (momShell R k j))).mulVec v) := htri
    _ ≤ 1 * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v +
        (2700 * C_Ks) * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
        add_le_add (hterm1.trans hterm1') hterm2
    _ = C_Cs * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
        dsimp only [C_Cs, C_Ks]; ring

/-- **Eq. `(str:BClow)` (Lemma 2.5(iii)):**
From `(str:Cshell)`, `P_1^{low} ≤ P_{J_0}` (`R ≥ 16`), and `R γ_m ≥ 2^j` on `J_j`, proves both
low-energy and `H₁^{-1/4}` operator-norm bounds for `B₁^{n/2} C_x`. -/
theorem reflC_BClow_opNorm_le {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    {W R r0 rN C_K : ℝ} (hW : 1 ≤ W) (hR : 16 ≤ R) (hCK : 0 ≤ C_K)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk : ∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi)
    (hk_step : ∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
      Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m)
    (hw_eig : ∀ m : Fin (N + 1),
      (robinLaplacian N r0 rN).mulVec (w m) = (2 * Real.sin (k m / 2) ^ 2) • w m)
    (hw_ortho : ∀ m n : Fin (N + 1), dotProduct (w m) (w n) = if m = n then 1 else 0)
    (hw_linf : ∀ m j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R))
    (hw_diff : ∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
      |w m j - w m ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩| ≤
        2 * k m / Real.sqrt (W * R))
    (C K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hCK_rel : C = (1 - K) * reflStilde N w x)
    (hKhs : ∀ m : ℕ, 1 ≤ m →
      hsNormSq (matB1Pow N (betaR R) k ((m : ℝ) / 2) * K * matB1Pow N (betaR R) k ((m : ℝ) / 2)) ≤
        C_K * (max (R / (m : ℝ)) 1) ^ (1 / 4 : ℝ) * Real.exp (-(2 * kappaR R * (m : ℝ) / R)))
    {n : ℕ} (hn : 1 ≤ n) :
    let C_Cs := 1 + 2700 * Real.sqrt (2 * Real.exp 12 * C_K)
    let P1low := shellProj (Finset.univ.filter fun m : Fin (N + 1) =>
      R * modeGamma (betaR R) (k m) ≤ (9 / 5 : ℝ) * kappa)
    (∀ v : Fin (N + 1) → ℝ,
      l2Norm ((matB1Pow N (betaR R) k ((n : ℝ) / 2) * C * P1low).mulVec v) ≤
        (2 * C_Cs) * (max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) ∧
    (∀ v : Fin (N + 1) → ℝ,
      l2Norm ((matB1Pow N (betaR R) k ((n : ℝ) / 2) * C * matH1NegQuarter N R k).mulVec v) ≤
        (20 * C_Cs) * (max (R / (n : ℝ)) 1) ^ (1 / 8 : ℝ) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) := by
  intro C_Cs P1low
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set B1 := matB1Pow N (betaR R) k ((n : ℝ) / 2)
  set Jmax := Nat.ceil (R * Real.pi / kappa) + 1
  set xn : ℝ := max (R / (n : ℝ)) 1
  have hxn_ge1 : 1 ≤ xn := le_max_right _ _
  have hxn18_ge1 : 1 ≤ xn ^ (1 / 8 : ℝ) := Real.one_le_rpow hxn_ge1 (by norm_num)
  have hCs_nn : 0 ≤ C_Cs := by dsimp [C_Cs]; positivity
  have hCshell : ∀ (j : ℕ) (v : Fin (N + 1) → ℝ),
      l2Norm ((B1 * C * shellProj (momShell R k j)).mulVec v) ≤
        C_Cs * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
          Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
    fun j v => reflC_shell_opNorm_le hx1 hxN hW hR1 hCK hk hk_step hw_eig hw_ortho
      hw_linf hw_diff C K hCK_rel hKhs hn j v
  constructor
  · intro v
    have hsub : shellProj (momShell R k 0) * P1low = P1low := by
      have hinc := lowEnergy_subset_momShell_zero hR hk
      unfold P1low shellProj
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext m
      by_cases hm : m ∈ Finset.univ.filter (fun m : Fin (N + 1) =>
          R * modeGamma (betaR R) (k m) ≤ (9 / 5 : ℝ) * kappa)
      · rw [ite_eq_left (hinc hm), ite_eq_left hm, one_mul]
      · rw [ite_eq_right hm, mul_zero]
    calc l2Norm ((B1 * C * P1low).mulVec v)
        = l2Norm ((B1 * C * shellProj (momShell R k 0)).mulVec (P1low.mulVec v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (B1 * C), hsub]
      _ ≤ C_Cs * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ (0 : ℕ)) ^ (1 / 8 : ℝ)) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm (P1low.mulVec v) := hCshell 0 _
      _ ≤ C_Cs * (xn ^ (1 / 8 : ℝ) + 1) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
          simp only [pow_zero, Real.one_rpow]
          exact mul_le_mul_of_nonneg_left (l2Norm_shellProj_le _ v) (by positivity)
      _ ≤ (2 * C_Cs) * xn ^ (1 / 8 : ℝ) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by
          have hnn : 0 ≤ C_Cs * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
            mul_nonneg (mul_nonneg hCs_nn (Real.exp_pos _).le) (l2Norm_nonneg v)
          nlinarith
  · intro v
    have hsumP : ∑ j ∈ Finset.range Jmax, shellProj (momShell R k j) = 1 :=
      sum_shellProj_momShell_eq_one hRpos hk
    have hdecomp : B1 * C * matH1NegQuarter N R k =
        ∑ j ∈ Finset.range Jmax,
          (B1 * C * shellProj (momShell R k j)) *
            (shellProj (momShell R k j) * matH1NegQuarter N R k) := by
      have hstep : ∑ j ∈ Finset.range Jmax,
          (B1 * C * shellProj (momShell R k j)) *
            (shellProj (momShell R k j) * matH1NegQuarter N R k) =
          B1 * C * (∑ j ∈ Finset.range Jmax, shellProj (momShell R k j)) * matH1NegQuarter N R k := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (shellProj (momShell R k j)) (shellProj (momShell R k j)),
          shellProj_mul_self]
      rw [hstep, hsumP, Matrix.mul_one]
    rw [hdecomp, Matrix.sum_mulVec]
    have hH1_shell : ∀ j : ℕ,
        l2Norm ((shellProj (momShell R k j) * matH1NegQuarter N R k).mulVec v) ≤
          ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) * l2Norm v := fun j => by
      have hdiag : shellProj (momShell R k j) * matH1NegQuarter N R k =
          Matrix.diagonal fun m =>
            (if m ∈ momShell R k j then (1 : ℝ) else 0) *
              (R * modeGamma (betaR R) (k m)) ^ (-1 / 4 : ℝ) := by
        unfold shellProj matH1NegQuarter; rw [Matrix.diagonal_mul_diagonal]
      rw [hdiag]
      apply l2Norm_mulVec_diag_le _ (by positivity)
      intro m
      by_cases hm : m ∈ momShell R k j
      · rw [ite_eq_left hm, one_mul]
        have hge : (2 : ℝ) ^ j ≤ R * modeGamma (betaR R) (k m) :=
          two_pow_le_R_mul_modeGamma hRpos (hk m).1 (hk m).2 hm
        have hpos_m : 0 < R * modeGamma (betaR R) (k m) := lt_of_lt_of_le (by positivity) hge
        rw [abs_of_nonneg (Real.rpow_nonneg hpos_m.le _)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      · rw [ite_eq_right hm, zero_mul, abs_zero]; positivity
    calc l2Norm (∑ j ∈ Finset.range Jmax,
            ((B1 * C * shellProj (momShell R k j)) *
              (shellProj (momShell R k j) * matH1NegQuarter N R k)).mulVec v)
        ≤ ∑ j ∈ Finset.range Jmax,
            l2Norm (((B1 * C * shellProj (momShell R k j)) *
              (shellProj (momShell R k j) * matH1NegQuarter N R k)).mulVec v) := l2Norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range Jmax,
            (C_Cs * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
              ((xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) * ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Matrix.mulVec_mulVec]
          calc l2Norm ((B1 * C * shellProj (momShell R k j)).mulVec
                  ((shellProj (momShell R k j) * matH1NegQuarter N R k).mulVec v))
              ≤ C_Cs * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
                  Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
                  l2Norm ((shellProj (momShell R k j) * matH1NegQuarter N R k).mulVec v) := hCshell j _
            _ ≤ C_Cs * (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
                  Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) *
                  (((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) * l2Norm v) :=
                mul_le_mul_of_nonneg_left (hH1_shell j) (by positivity)
            _ = _ := by ring
      _ = (C_Cs * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
            ∑ j ∈ Finset.range Jmax,
              (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) * ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_Cs * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v) *
            (20 * xn ^ (1 / 8 : ℝ)) := by
          have hsum_le : ∑ j ∈ Finset.range Jmax,
                (xn ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) * ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) ≤
              20 * xn ^ (1 / 8 : ℝ) :=
            ((summable_dyadic_H1_neg_quarter xn).sum_le_tsum (Finset.range Jmax)
              (fun _ _ => by positivity)).trans (dyadic_H1_neg_quarter_sum_le hxn_ge1)
          have hnn : 0 ≤ C_Cs * Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v :=
            mul_nonneg (mul_nonneg hCs_nn (Real.exp_pos _).le) (l2Norm_nonneg v)
          exact mul_le_mul_of_nonneg_left hsum_le hnn
      _ = (20 * C_Cs) * xn ^ (1 / 8 : ℝ) *
            Real.exp (-(kappaR R * (n : ℝ) / (2 * R))) * l2Norm v := by ring

/-- **One-particle shell projection bound for even basis vectors (eq. `str:1p-bds`):**
For every even basis vector `e_{2 i}` and dyadic shell `J_j`,
`l2Norm ((shellProj (momShell R k j)).mulVec (fun m => dotProduct (modeEPlus N β (k m) (w m)) e_{2i}))
  ≤ Real.sqrt 18 * Real.sqrt ((2 : ℝ) ^ j / R)`. -/
theorem oneParticle_even_shell_proj_le {N : ℕ} {W R β : ℝ} (hW : 1 ≤ W) (hR : 0 < R)
    {k : Fin (N + 1) → ℝ} {w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hk_pos : ∀ m : Fin (N + 1), 0 < k m)
    (hk_step : ∀ m : Fin (N + 1), (hm : m.val + 1 < N + 1) →
      Real.pi / (3 * W * R) ≤ k ⟨m.val + 1, hm⟩ - k m)
    (hw_linf : ∀ m i : Fin (N + 1), |w m i| ≤ 2 / Real.sqrt (W * R))
    (hodd : ∀ (m : Fin (N + 1)) (a : Fin (2 * (N + 1))),
      a.val % 2 = 0 → modeVVec N β (k m) (w m) a = 0)
    (i : Fin (N + 1)) (j : ℕ) :
    l2Norm ((shellProj (momShell R k j)).mulVec
      (fun m => dotProduct (modeEPlus N β (k m) (w m)) (stdVec2 N ⟨2 * i.val, by omega⟩))) ≤
      Real.sqrt 18 * Real.sqrt ((2 : ℝ) ^ j / R) := by
  have hWR_pos : 0 < W * R := by positivity
  have hcard : ((momShell R k j).card : ℝ) ≤ 9 * W * (2 : ℝ) ^ j :=
    momShell_card_le hW hR hk_pos hk_step j
  have hsq : l2Norm ((shellProj (momShell R k j)).mulVec
        (fun m => dotProduct (modeEPlus N β (k m) (w m)) (stdVec2 N ⟨2 * i.val, by omega⟩))) ^ 2 ≤
      (Real.sqrt 18 * Real.sqrt ((2 : ℝ) ^ j / R)) ^ 2 := by
    rw [l2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    unfold l2NormSq
    have hterm : ∀ m : Fin (N + 1),
        ((shellProj (momShell R k j)).mulVec
          (fun m => dotProduct (modeEPlus N β (k m) (w m)) (stdVec2 N ⟨2 * i.val, by omega⟩)) m) ^ 2 =
        if m ∈ momShell R k j then (1 / 2 : ℝ) * w m i ^ 2 else 0 := fun m => by
      simp only [shellProj, Matrix.mulVec_diagonal]
      by_cases hm : m ∈ momShell R k j
      · rw [ite_eq_left hm, one_mul, ite_eq_left hm]
        have hdot : dotProduct (modeEPlus N β (k m) (w m)) (stdVec2 N ⟨2 * i.val, by omega⟩) =
            (1 / Real.sqrt 2) * w m i := by
          rw [dotProduct, Finset.sum_eq_single (⟨2 * i.val, by omega⟩ : Fin (2 * (N + 1)))]
          · simp only [stdVec2, ↓reduceIte, mul_one, modeEPlus, Pi.add_apply]
            rw [hodd m ⟨2 * i.val, by omega⟩ (by dsimp; omega), add_zero]
            simp only [modeUVec, show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
              show (2 * i.val) / 2 = i.val by omega, Fin.eta]
          · intro a _ ha; simp [stdVec2, ha]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hdot, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      · rw [ite_eq_right hm, zero_mul, zero_pow (by norm_num), ite_eq_right hm]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun m : Fin (N + 1) => m ∈ momShell R k j) = momShell R k j := by
      ext m; simp
    rw [hfilt]
    calc ∑ m ∈ momShell R k j, (1 / 2 : ℝ) * w m i ^ 2
        ≤ ∑ _m ∈ momShell R k j, (2 / (W * R)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hw2 : w m i ^ 2 ≤ 4 / (W * R) := by
            rw [← sq_abs (w m i)]
            calc |w m i| ^ 2 ≤ (2 / Real.sqrt (W * R)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hw_linf m i) 2
              _ = 4 / (W * R) := by rw [div_pow, Real.sq_sqrt hWR_pos.le]; norm_num
          calc (1 / 2 : ℝ) * w m i ^ 2 ≤ (1 / 2 : ℝ) * (4 / (W * R)) := by linarith
            _ = 2 / (W * R) := by ring
      _ = ((momShell R k j).card : ℝ) * (2 / (W * R)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * W * (2 : ℝ) ^ j) * (2 / (W * R)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 18 * ((2 : ℝ) ^ j / R) := by
          have hW0 : W ≠ 0 := by linarith
          field_simp [hW0, hR.ne']; ring
  exact le_of_sq_le_sq hsq (by positivity)

end IsingAiryLowerBound.Proofs
