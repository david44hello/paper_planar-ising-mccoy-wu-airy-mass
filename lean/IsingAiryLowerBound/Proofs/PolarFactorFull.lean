-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import IsingAiryLowerBound.Proofs.PolarFactor

@[expose] public section

/-!
# Full Polar-Factor Bogoliubov Contraction Theorem (Lemma 4.1(ii))

Proves the complete finite-dimensional polar-factor contraction theorem of Paper 261-P
Lemma 4.1(ii) without any assumed contraction or spectral hypothesis:

Given any real `n × n` matrices `B, P, Q` satisfying:
- `B = P * Q`,
- `Pᵀ = P` and `∀ x ≠ 0, 0 < ⟨x, P x⟩` (`P` symmetric positive definite),
- `Qᵀ * Q = 1` (`Q` orthogonal),
- `∀ x ≠ 0, 0 < ⟨x, B x⟩` (symmetric part `½(B + Bᵀ)` strictly positive definite),

we prove:
1. `½(Q + Qᵀ)` is strictly positive definite (`∀ x ≠ 0, 0 < ⟨x, ½(Q + Qᵀ) x⟩`),
2. Setting `U := (1 / √2) • (Q + 1)` and `V := (1 / √2) • (Q - 1)`, `U` is invertible
   and `‖(V * U⁻¹) z‖₂² < ‖z‖₂²` for every nonzero `z : Fin n → ℝ`.
-/

namespace IsingAiryLowerBound.Proofs

open Matrix
open scoped Matrix ComplexOrder

section PolarFactorFull

variable {n : ℕ}

private lemma realQuad_eq_sum_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    realQuad M x = ∑ i : Fin n, x i * M.mulVec x i := by
  unfold realQuad
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma complexQuad_map_ofReal_re (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (complexQuad (M.map Complex.ofReal) z).re =
      realQuad M (fun i => (z i).re) + realQuad M (fun i => (z i).im) := by
  unfold complexQuad realQuad
  simp only [Complex.re_sum, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma complexQuad_map_ofReal_im_of_symm {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Mᵀ = M) (z : Fin n → ℂ) :
    (complexQuad (M.map Complex.ofReal) z).im = 0 := by
  unfold complexQuad
  simp only [Complex.im_sum, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      (((z i).re * M i j - -(z i).im * 0) * (z j).im +
       ((z i).re * 0 + -(z i).im * M i j) * (z j).re) =
      (∑ i : Fin n, ∑ j : Fin n, (z i).re * M i j * (z j).im) -
      (∑ i : Fin n, ∑ j : Fin n, (z i).im * M i j * (z j).re) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (z i).im * M i j * (z j).re =
      ∑ i : Fin n, ∑ j : Fin n, (z i).re * M i j * (z j).im := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : M j i = M i j := by
      have := congrFun (congrFun hM i) j
      simpa [Matrix.transpose_apply] using this
    rw [hsym]; ring
  rw [hswap, sub_self]

private lemma complexQuad_map_ofReal_re_pos {M : Matrix (Fin n) (Fin n) ℝ}
    (hMpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad M x) {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < (complexQuad (M.map Complex.ofReal) z).re := by
  rw [complexQuad_map_ofReal_re]
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ realQuad M x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [realQuad]
    · exact le_of_lt (hMpos x hx)
  have hor : (fun i => (z i).re) ≠ 0 ∨ (fun i => (z i).im) ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    have hre : (z i).re = 0 := congrFun h.1 i
    have him : (z i).im = 0 := congrFun h.2 i
    exact Complex.ext hre him
  rcases hor with hre | him
  · linarith [hMpos _ hre, hnn (fun i => (z i).im)]
  · linarith [hMpos _ him, hnn (fun i => (z i).re)]

private lemma complexQuad_eq_sum_mulVec (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    complexQuad M z = ∑ i : Fin n, star (z i) * M.mulVec z i := by
  unfold complexQuad
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma complexQuad_conjTranspose (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    complexQuad Mᴴ z = star (complexQuad M z) := by
  unfold complexQuad
  simp only [star_sum, star_mul', star_star, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma norm_sq_pos_of_ne_zero {z : Fin n → ℂ} (hz : z ≠ 0) :
    (∑ i : Fin n, star (z i) * z i) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.zero_re] at hre
  have hterm : ∀ i : Fin n, 0 ≤ (z i).re * (z i).re - -(z i).im * (z i).im := fun i => by
    nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hre
  apply hz
  funext i
  have hi := hall i (Finset.mem_univ i)
  have h1 : (z i).re = 0 := by nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
  have h2 : (z i).im = 0 := by nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
  exact Complex.ext h1 h2

/-- **Symmetric part of orthogonal polar factor is strictly positive definite (Lemma 4.1(ii)):**
If `B = P * Q` with `P` real symmetric positive definite, `Q` real orthogonal (`Qᵀ * Q = 1`),
and `⟨x, B x⟩ > 0` for all `x ≠ 0`, then `⟨x, ½(Q + Qᵀ) x⟩ > 0` for all `x ≠ 0`. -/
theorem polar_factor_symm_pos_def
    {B P Q : Matrix (Fin n) (Fin n) ℝ}
    (hBPQ : B = P * Q)
    (hPsymm : Pᵀ = P)
    (hPpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad P x)
    (hQorth : Qᵀ * Q = 1)
    (hBpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad B x) :
    ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad ((1 / 2 : ℝ) • (Q + Qᵀ)) x := by
  have hQorth' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQorth
  set H : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (Q + Qᵀ)
  have hHsymm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [H]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hQH : Q * H = H * Q := by
    dsimp only [H]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hQorth', hQorth]
  -- Step 1: Every eigenvalue `μ = hHsymm.eigenvalues k` of `H` is strictly positive!
  have heig_pos : ∀ k : Fin n, 0 < hHsymm.eigenvalues k := by
    intro k
    set μ : ℝ := hHsymm.eigenvalues k
    let Hc : Matrix (Fin n) (Fin n) ℂ := H.map Complex.ofReal
    let Qc : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
    let Pc : Matrix (Fin n) (Fin n) ℂ := P.map Complex.ofReal
    have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
      intro A B; ext i j
      simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have hQHc : Qc * Hc = Hc * Qc := by
      dsimp only [Qc, Hc]
      rw [hmap_mul, hmap_mul, hQH]
    let E : Submodule ℂ (Fin n → ℂ) :=
      LinearMap.ker (Hc.mulVecLin - (μ : ℂ) • LinearMap.id)
    -- `E` is nontrivial: lift the real eigenvector `hHsymm.eigenvectorBasis k` to `ℂ`
    have hE_nontriv : Nontrivial E := by
      let v : Fin n → ℝ := (hHsymm.eigenvectorBasis k).ofLp
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hn : ‖hHsymm.eigenvectorBasis k‖ = 1 := hHsymm.eigenvectorBasis.orthonormal.1 k
        have hzero : hHsymm.eigenvectorBasis k = 0 := by
          ext i; exact congrFun hv0 i
        rw [hzero, norm_zero] at hn
        norm_num at hn
      have hv_eig : H.mulVec v = μ • v := by
        have := hHsymm.mulVec_eigenvectorBasis k
        simpa [v, μ] using this
      let vc : Fin n → ℂ := fun i => (v i : ℂ)
      have hvc_mem : vc ∈ E := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.mulVecLin_apply, sub_eq_zero]
        funext i
        have hi := congrFun hv_eig i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        simp only [Hc, vc, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Complex.ofReal_mul, ← hi]
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      have hvc_ne : (⟨vc, hvc_mem⟩ : E) ≠ 0 := by
        intro h0
        apply hv_ne
        funext i
        have hi := congrFun (congrArg Subtype.val h0) i
        exact Complex.ofReal_eq_zero.mp hi
      exact ⟨⟨⟨vc, hvc_mem⟩, 0, hvc_ne⟩⟩
    -- `Qc` preserves `E` because `Qc * Hc = Hc * Qc`
    have hQ_inv : ∀ w ∈ E, Qc.mulVecLin w ∈ E := by
      intro w hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.mulVecLin_apply, sub_eq_zero] at hw ⊢
      calc Hc.mulVec (Qc.mulVec w) = (Hc * Qc).mulVec w := Matrix.mulVec_mulVec w Hc Qc
        _ = (Qc * Hc).mulVec w := by rw [hQHc]
        _ = Qc.mulVec (Hc.mulVec w) := (Matrix.mulVec_mulVec w Qc Hc).symm
        _ = Qc.mulVec ((μ : ℂ) • w) := by rw [hw]
        _ = (μ : ℂ) • Qc.mulVec w := Matrix.mulVec_smul Qc (μ : ℂ) w
    let f : Module.End ℂ E := LinearMap.restrict Qc.mulVecLin hQ_inv
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue f
    have hne_eig : f.eigenspace lam ≠ ⊥ := hlam
    obtain ⟨⟨z, hzE⟩, hz_eig, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_eig
    have hz_ne0 : z ≠ 0 := fun h0 => hz_ne (Subtype.ext h0)
    have hQz : Qc.mulVec z = lam • z := by
      have h1 : f ⟨z, hzE⟩ = lam • ⟨z, hzE⟩ := (Module.End.mem_eigenspace_iff).mp hz_eig
      exact congrArg Subtype.val h1
    have hHz : Hc.mulVec z = (μ : ℂ) • z := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.mulVecLin_apply, sub_eq_zero] at hzE
      exact hzE
    -- Compute `complexQuad Hc z` two ways: `(μ : ℂ) * ‖z‖² = (lam.re : ℂ) * ‖z‖²`
    have hqH1 : complexQuad Hc z = (μ : ℂ) * ∑ i : Fin n, star (z i) * z i := by
      rw [complexQuad_eq_sum_mulVec, hHz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hHc_eq : Hc = ((1 / 2 : ℝ) : ℂ) • (Qc + Qcᴴ) := by
      ext i j
      simp only [Hc, H, Qc, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal]
    have hqQ : complexQuad Qc z = lam * ∑ i : Fin n, star (z i) * z i := by
      rw [complexQuad_eq_sum_mulVec, hQz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hqQh : complexQuad Qcᴴ z = star lam * ∑ i : Fin n, star (z i) * z i := by
      rw [complexQuad_conjTranspose, hqQ, star_mul']
      have hstar_norm : star (∑ i : Fin n, star (z i) * z i) = ∑ i : Fin n, star (z i) * z i := by
        simp only [star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hstar_norm]
    have hqH2 : complexQuad Hc z = (lam.re : ℂ) * ∑ i : Fin n, star (z i) * z i := by
      have hlin : complexQuad Hc z =
          ((1 / 2 : ℝ) : ℂ) * (complexQuad Qc z + complexQuad Qcᴴ z) := by
        unfold complexQuad
        rw [hHc_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      rw [hlin, hqQ, hqQh]
      have hre_id : ((1 / 2 : ℝ) : ℂ) * (lam + star lam) = (lam.re : ℂ) := by
        apply Complex.ext <;> simp [Complex.star_def] <;> ring
      calc ((1 / 2 : ℝ) : ℂ) * (lam * ∑ i : Fin n, star (z i) * z i +
              star lam * ∑ i : Fin n, star (z i) * z i)
          = (((1 / 2 : ℝ) : ℂ) * (lam + star lam)) * ∑ i : Fin n, star (z i) * z i := by ring
        _ = (lam.re : ℂ) * ∑ i : Fin n, star (z i) * z i := by rw [hre_id]
    have hμ_eq_re : μ = lam.re := by
      have hnorm_ne := norm_sq_pos_of_ne_zero hz_ne0
      have heq_c : (μ : ℂ) = (lam.re : ℂ) := mul_right_cancel₀ hnorm_ne (hqH1.symm.trans hqH2)
      exact Complex.ofReal_injective heq_c
    rw [hμ_eq_re]
    have hP_pos_c : 0 < (complexQuad Pc z).re := complexQuad_map_ofReal_re_pos hPpos hz_ne0
    have hP_im_c : (complexQuad Pc z).im = 0 := complexQuad_map_ofReal_im_of_symm hPsymm z
    have hB_pos_c : 0 < (complexQuad (Pc * Qc) z).re := by
      have hPQ_eq : Pc * Qc = B.map Complex.ofReal := by
        dsimp only [Pc, Qc]; rw [hmap_mul, ← hBPQ]
      rw [hPQ_eq]
      exact complexQuad_map_ofReal_re_pos hBpos hz_ne0
    exact polar_eigval_re_pos hQz hP_pos_c hP_im_c hB_pos_c
  -- Step 2: Expand `realQuad H x` in the orthonormal eigenbasis of `H`
  intro x hx
  let b := hHsymm.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hxE_ne : xE ≠ 0 := fun h0 => hx (funext fun i => congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) h0)
  have hx_repr : xE = ∑ k : Fin n, inner ℝ (b k) xE • b k := (b.sum_repr' xE).symm
  have hHx_repr : WithLp.toLp 2 (H.mulVec x) =
      ∑ k : Fin n, (hHsymm.eigenvalues k * inner ℝ (b k) xE) • b k := by
    calc WithLp.toLp 2 (H.mulVec x)
        = Matrix.toEuclideanLin H xE := rfl
      _ = Matrix.toEuclideanLin H (∑ k : Fin n, inner ℝ (b k) xE • b k) := by rw [← hx_repr]
      _ = ∑ k : Fin n, Matrix.toEuclideanLin H (inner ℝ (b k) xE • b k) := map_sum _ _ _
      _ = ∑ k : Fin n, (hHsymm.eigenvalues k * inner ℝ (b k) xE) • b k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hbk : Matrix.toEuclideanLin H (b k) = hHsymm.eigenvalues k • b k := by
          ext i
          exact congrFun (hHsymm.mulVec_eigenvectorBasis k) i
        rw [map_smul, hbk, smul_smul, mul_comm]
  have hquad_eq : realQuad H x = ∑ k : Fin n, hHsymm.eigenvalues k * (inner ℝ (b k) xE) ^ 2 := by
    rw [realQuad_eq_sum_mulVec]
    have hinner : inner ℝ xE (WithLp.toLp 2 (H.mulVec x)) = ∑ i : Fin n, x i * H.mulVec x i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, xE, mul_comm]
    rw [← hinner, hHx_repr, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, real_inner_comm xE (b k)]
    ring
  rw [hquad_eq]
  have hsum_sq_pos : 0 < ∑ k : Fin n, (inner ℝ (b k) xE) ^ 2 := by
    have hparseval : ∑ k : Fin n, ‖inner ℝ (b k) xE‖ ^ 2 = ‖xE‖ ^ 2 := b.sum_sq_norm_inner_right xE
    have hne : 0 < ‖xE‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxE_ne)
    rw [← hparseval] at hne
    simpa [Real.norm_eq_abs, sq_abs] using hne
  obtain ⟨k0, _, hk0⟩ : ∃ k ∈ Finset.univ, 0 < (inner ℝ (b k) xE) ^ 2 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ k : Fin n, (inner ℝ (b k) xE) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun k hk => hall k hk
    linarith
  have hterm_pos : 0 < hHsymm.eigenvalues k0 * (inner ℝ (b k0) xE) ^ 2 :=
    mul_pos (heig_pos k0) hk0
  have hterm_le : hHsymm.eigenvalues k0 * (inner ℝ (b k0) xE) ^ 2 ≤
      ∑ k : Fin n, hHsymm.eigenvalues k * (inner ℝ (b k) xE) ^ 2 :=
    Finset.single_le_sum (f := fun k => hHsymm.eigenvalues k * (inner ℝ (b k) xE) ^ 2)
      (fun k _ => mul_nonneg (heig_pos k).le (sq_nonneg _)) (Finset.mem_univ k0)
  linarith

/-- **Full Polar-Factor Bogoliubov Contraction Theorem (Lemma 4.1(ii)):**
Given any real `n × n` matrices `B, P, Q` with `B = P * Q`, `P` symmetric positive definite,
`Q` orthogonal (`Qᵀ * Q = 1`), and `⟨x, B x⟩ > 0` for all `x ≠ 0`:
setting `U := (1 / √2) • (Q + 1)` and `V := (1 / √2) • (Q - 1)`,
1. `U` is invertible (`∃ Uinv, U * Uinv = 1 ∧ Uinv * U = 1`), and
2. `‖(V * U⁻¹) z‖₂² < ‖z‖₂²` for every nonzero `z : Fin n → ℝ`. -/
theorem polar_factor_bogoliubov_contraction
    {B P Q : Matrix (Fin n) (Fin n) ℝ}
    (hBPQ : B = P * Q)
    (hPsymm : Pᵀ = P)
    (hPpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad P x)
    (hQorth : Qᵀ * Q = 1)
    (hBpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < realQuad B x) :
    let U : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q + 1)
    let V : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt 2) • (Q - 1)
    ∃ Uinv : Matrix (Fin n) (Fin n) ℝ,
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      ∀ z : Fin n → ℝ, z ≠ 0 →
        (∑ i : Fin n, ((V * Uinv).mulVec z i) ^ 2) < (∑ i : Fin n, (z i) ^ 2) := by
  intro U V
  have hQsymm := polar_factor_symm_pos_def hBPQ hPsymm hPpos hQorth hBpos
  have hUV_lt : ∀ x : Fin n → ℝ, x ≠ 0 →
      (∑ i : Fin n, (V.mulVec x i) ^ 2) < (∑ i : Fin n, (U.mulVec x i) ^ 2) := by
    intro x hx
    have hdiff := bogoliubov_norm_sq_sub Q x
    have hU_eq : ∀ i, U.mulVec x i = (Q.mulVec x i + x i) / Real.sqrt 2 := fun i => by
      dsimp only [U]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hV_eq : ∀ i, V.mulVec x i = (Q.mulVec x i - x i) / Real.sqrt 2 := fun i => by
      dsimp only [V]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hU2 : (∑ i : Fin n, (U.mulVec x i) ^ 2) =
        ∑ i : Fin n, ((Q.mulVec x i + x i) / Real.sqrt 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hU_eq i]
    have hV2 : (∑ i : Fin n, (V.mulVec x i) ^ 2) =
        ∑ i : Fin n, ((Q.mulVec x i - x i) / Real.sqrt 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hV_eq i]
    rw [hU2, hV2]
    have hpos := hQsymm x hx
    linarith [hdiff, hpos]
  have hU_inj : Function.Injective U.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hlt := hUV_lt x hne
    have hU0 : ∀ i, U.mulVec x i = 0 := fun i => congrFun hx i
    simp only [hU0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at hlt
    have hnn : 0 ≤ ∑ i : Fin n, (V.mulVec x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hU_det_ne : U.det ≠ 0 := by
    intro hdet
    have hlin := Matrix.mulVec_injective_iff_isUnit.mp hU_inj
    exact (Matrix.isUnit_iff_isUnit_det U).mp hlin |>.ne_zero hdet
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hU_det_ne
  refine ⟨U⁻¹, Matrix.mul_nonsing_inv U hU_unit, Matrix.nonsing_inv_mul U hU_unit, ?_⟩
  exact fun z hz => strict_contraction_of_norm_lt (Matrix.mul_nonsing_inv U hU_unit) hUV_lt z hz

end PolarFactorFull

end IsingAiryLowerBound.Proofs
