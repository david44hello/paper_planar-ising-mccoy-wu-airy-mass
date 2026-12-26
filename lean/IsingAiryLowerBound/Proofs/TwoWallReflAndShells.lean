-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Proofs.ReflectionAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Two-Wall Reflection Sum, Rank-2 `[S₁, Sₓ]`, Dyadic Shell Sums, and Exponential Series

Proves four self-contained analytic/algebraic ingredients of Paper 261-P:
1. Exact two-wall reflection sum `∑_{x=1}^N (sgn_x(j₁) sgn_x(j₂) - 1) = -2 |j₂ - j₁|` (Lemma 2.6(iii)).
2. Exact rank-2 commutator `[S₁, Sₓ] = [Sₓ, S₁⁻¹] = 2s (|e_{2x}⟩⟨e_{2x-1}| - |e_{2x-1}⟩⟨e_{2x}|)` (Lemma 2.5(ii), eq. `str:Mcomm`).
3. Exact dyadic momentum-shell geometric sum bounds yielding eqs. `str:Cshell`–`str:BClow` (Lemma 2.5(iii)).
4. Elementary exponential series bound `∑_{m≥1} e^{-x m} ≤ 1/x` (Lemma 4.1(i)–(ii)).
-/

namespace IsingAiryLowerBound.Proofs

/-- Pointwise identity for two-wall reflection sign product (Lemma 2.6(iii)). -/
theorem sgnVal_mul_sub_one (x j₁ j₂ : ℕ) :
    sgnVal x j₁ * sgnVal x j₂ - 1 =
      if min j₁ j₂ < x ∧ x ≤ max j₁ j₂ then (-2 : ℝ) else 0 := by
  unfold sgnVal
  by_cases h1 : j₁ < x <;> by_cases h2 : j₂ < x
  · have : ¬(min j₁ j₂ < x ∧ x ≤ max j₁ j₂) := by omega
    simp [h1, h2]
  · have : min j₁ j₂ < x ∧ x ≤ max j₁ j₂ := by omega
    simp [h1, h2, this]; norm_num
  · have : min j₁ j₂ < x ∧ x ≤ max j₁ j₂ := by omega
    simp [h1, h2, this]; norm_num
  · have : ¬(min j₁ j₂ < x ∧ x ≤ max j₁ j₂) := by omega
    simp [h1, h2, this]

/-- Exact finite-`R` two-wall reflection sum (Lemma 2.6(iii)):
`∑_{x=1}^N (sgn_x(j₁) sgn_x(j₂) - 1) = -2 |j₂ - j₁|`. -/
theorem two_wall_reflection_sum (N j₁ j₂ : ℕ) (h1 : j₁ ≤ N) (h2 : j₂ ≤ N) :
    ∑ x ∈ Finset.Icc 1 N, (sgnVal x j₁ * sgnVal x j₂ - 1) =
      -2 * |(j₂ : ℝ) - (j₁ : ℝ)| := by
  simp_rw [sgnVal_mul_sub_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.Icc 1 N).filter (fun x => min j₁ j₂ < x ∧ x ≤ max j₁ j₂) =
      Finset.Ioc (min j₁ j₂) (max j₁ j₂) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hfilt, Nat.card_Ioc]
  have habs : ((max j₁ j₂ - min j₁ j₂ : ℕ) : ℝ) = |(j₂ : ℝ) - (j₁ : ℝ)| := by
    by_cases hle : j₁ ≤ j₂
    · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    · push Not at hle
      rw [max_eq_left (le_of_lt hle), min_eq_right (le_of_lt hle), Nat.cast_sub (le_of_lt hle),
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hle))]
      ring
  rw [habs]; ring

/-- Off-diagonal partner of index `k` in `matS1` (`2j - 1 ↔ 2j` for `1 ≤ j ≤ N`, fixed at `0, 2N+1`). -/
def s1Partner (N : ℕ) (k : Fin (2 * N + 2)) : Fin (2 * N + 2) :=
  if h1 : k.val = 0 ∨ k.val = 2 * N + 1 then k
  else if h2 : k.val % 2 = 1 then ⟨k.val + 1, by omega⟩
  else ⟨k.val - 1, by omega⟩

theorem s1Partner_val_of_end (N : ℕ) (k : Fin (2 * N + 2))
    (h1 : k.val = 0 ∨ k.val = 2 * N + 1) : s1Partner N k = k := by
  unfold s1Partner; rw [dif_pos h1]

theorem s1Partner_val_of_odd (N : ℕ) (k : Fin (2 * N + 2))
    (h1 : ¬(k.val = 0 ∨ k.val = 2 * N + 1)) (h2 : k.val % 2 = 1) :
    (s1Partner N k).val = k.val + 1 := by
  unfold s1Partner; rw [dif_neg h1, dif_pos h2]

theorem s1Partner_val_of_even (N : ℕ) (k : Fin (2 * N + 2))
    (h1 : ¬(k.val = 0 ∨ k.val = 2 * N + 1)) (h2 : k.val % 2 ≠ 1) :
    (s1Partner N k).val = k.val - 1 := by
  unfold s1Partner; rw [dif_neg h1, dif_neg h2]

theorem s1Partner_invol (N : ℕ) (k : Fin (2 * N + 2)) :
    s1Partner N (s1Partner N k) = k := by
  have hk := k.isLt
  by_cases h1 : k.val = 0 ∨ k.val = 2 * N + 1
  · rw [s1Partner_val_of_end N k h1, s1Partner_val_of_end N k h1]
  · by_cases h2 : k.val % 2 = 1
    · have hp := s1Partner_val_of_odd N k h1 h2
      have ha : ¬((s1Partner N k).val = 0 ∨ (s1Partner N k).val = 2 * N + 1) := by omega
      have hb : (s1Partner N k).val % 2 ≠ 1 := by omega
      have hpp := s1Partner_val_of_even N (s1Partner N k) ha hb
      exact Fin.ext (by omega)
    · have hp := s1Partner_val_of_even N k h1 h2
      have ha : ¬((s1Partner N k).val = 0 ∨ (s1Partner N k).val = 2 * N + 1) := by omega
      have hb : (s1Partner N k).val % 2 = 1 := by omega
      have hpp := s1Partner_val_of_odd N (s1Partner N k) ha hb
      exact Fin.ext (by omega)

theorem s1Partner_ne_self (N : ℕ) (k : Fin (2 * N + 2))
    (h1 : ¬(k.val = 0 ∨ k.val = 2 * N + 1)) : s1Partner N k ≠ k := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases h2 : k.val % 2 = 1
  · have := s1Partner_val_of_odd N k h1 h2; omega
  · have := s1Partner_val_of_even N k h1 h2; omega

theorem s1Partner_not_end (N : ℕ) (k : Fin (2 * N + 2))
    (h1 : ¬(k.val = 0 ∨ k.val = 2 * N + 1)) :
    ¬((s1Partner N k).val = 0 ∨ (s1Partner N k).val = 2 * N + 1) := by
  have hk := k.isLt
  by_cases h2 : k.val % 2 = 1
  · have := s1Partner_val_of_odd N k h1 h2; omega
  · have := s1Partner_val_of_even N k h1 h2; omega

/-- Block-diagonal `2×2` hyperbolic matrix `S₁` on `Fin (2N + 2)` acting as `[[c, -s], [-s, c]]`
on pairs `(2j - 1, 2j)` (`1 ≤ j ≤ N`) and as `1` on `0` and `2N + 1`. -/
def matS1 (N : ℕ) (c s : ℝ) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 2)) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∨ i.val = 2 * N + 1 then (if i = j then 1 else 0)
    else if i = j then c
    else if j = s1Partner N i then -s
    else 0

/-- Inverse `S₁⁻¹` obtained by flipping `s ↦ -s`. -/
def matS1Inv (N : ℕ) (c s : ℝ) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 2)) ℝ :=
  matS1 N c (-s)

/-- Diagonal reflection matrix `𝒮ₓ = diag(-1_{k < 2x} + 1_{k ≥ 2x})` on `Fin (2N + 2)`. -/
def matSx (N x : ℕ) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 2)) ℝ :=
  Matrix.diagonal fun k : Fin (2 * N + 2) => if k.val < 2 * x then (-1 : ℝ) else 1

/-- Standard basis vector on `Fin (2N + 2)`. -/
def stdVec (N : ℕ) (k : Fin (2 * N + 2)) : Fin (2 * N + 2) → ℝ :=
  fun i => if i = k then 1 else 0

theorem matS1_mul_matS1Inv (N : ℕ) {c s : ℝ} (hcs : c ^ 2 - s ^ 2 = 1) :
    matS1 N c s * matS1Inv N c s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hiE : i.val = 0 ∨ i.val = 2 * N + 1
  · rw [Finset.sum_eq_single i]
    · simp only [matS1Inv, matS1, Matrix.of_apply, ↓reduceIte]
      rw [if_pos hiE, if_pos hiE, one_mul]
    · intro k _ hki
      simp only [matS1Inv, matS1, Matrix.of_apply]
      rw [if_pos hiE, if_neg (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · set p := s1Partner N i with hp_def
    have hp_ne : p ≠ i := s1Partner_ne_self N i hiE
    have hpE : ¬(p.val = 0 ∨ p.val = 2 * N + 1) := s1Partner_not_end N i hiE
    have hpp : s1Partner N p = i := s1Partner_invol N i
    have hsum_split :
        ∑ k : Fin (2 * N + 2), matS1 N c s i k * matS1Inv N c s k j =
          matS1 N c s i i * matS1Inv N c s i j +
          matS1 N c s i p * matS1Inv N c s p j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hp_mem : p ∈ (Finset.univ : Finset (Fin (2 * N + 2))).erase i :=
        Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p⟩
      rw [← Finset.add_sum_erase _ _ hp_mem]
      have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin (2 * N + 2))).erase i).erase p,
          matS1 N c s i k * matS1Inv N c s k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkp : k ≠ p := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp only [matS1, Matrix.of_apply]
        rw [if_neg hiE, if_neg (Ne.symm hki), if_neg (by rwa [← hp_def]), zero_mul]
      rw [hrest, add_zero]
    rw [hsum_split]
    have h1 : matS1 N c s i i = c := by
      simp only [matS1, Matrix.of_apply, ↓reduceIte]; rw [if_neg hiE]
    have h2 : matS1 N c s i p = -s := by
      simp only [matS1, Matrix.of_apply]; rw [if_neg hiE, if_neg hp_ne.symm, if_pos hp_def]
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij
      have h3 : matS1Inv N c s i i = c := by
        simp only [matS1Inv, matS1, Matrix.of_apply, ↓reduceIte]; rw [if_neg hiE]
      have h4 : matS1Inv N c s p i = s := by
        simp only [matS1Inv, matS1, Matrix.of_apply]
        rw [if_neg hpE, if_neg hp_ne, if_pos hpp.symm, neg_neg]
      rw [h3, h4, if_pos rfl]; linarith
    · by_cases hjp : j = p
      · have h3 : matS1Inv N c s i j = s := by
          simp only [matS1Inv, matS1, Matrix.of_apply]
          rw [if_neg hiE, if_neg hij, if_pos (hjp.trans hp_def), neg_neg]
        have h4 : matS1Inv N c s p j = c := by
          simp only [matS1Inv, matS1, Matrix.of_apply]
          rw [if_neg hpE, if_pos hjp.symm]
        rw [h3, h4, if_neg hij]; ring
      · have h3 : matS1Inv N c s i j = 0 := by
          simp only [matS1Inv, matS1, Matrix.of_apply]
          rw [if_neg hiE, if_neg hij, if_neg (by rwa [← hp_def])]
        have h4 : matS1Inv N c s p j = 0 := by
          simp only [matS1Inv, matS1, Matrix.of_apply]
          rw [if_neg hpE, if_neg (Ne.symm hjp), if_neg (by rw [hpp]; exact Ne.symm hij)]
        rw [h3, h4, if_neg hij]; ring

/-- Exact rank-2 commutator `[S₁, 𝒮ₓ]` (Paper 261-P Lemma 2.5(ii), eq. `str:Mcomm`):
`S₁ 𝒮ₓ - 𝒮ₓ S₁ = 2s (|e_{2x}⟩⟨e_{2x-1}| - |e_{2x-1}⟩⟨e_{2x}|)`. -/
theorem matS1_comm_matSx (N x : ℕ) (c s : ℝ) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    matS1 N c s * matSx N x - matSx N x * matS1 N c s =
      (2 * s) • (rankOne (stdVec N ⟨2 * x, by omega⟩) (stdVec N ⟨2 * x - 1, by omega⟩) -
                 rankOne (stdVec N ⟨2 * x - 1, by omega⟩) (stdVec N ⟨2 * x, by omega⟩)) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [Matrix.sub_apply, matSx, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, rankOne, stdVec, Matrix.of_apply, matS1]
  set idxA : Fin (2 * N + 2) := ⟨2 * x, by omega⟩
  set idxB : Fin (2 * N + 2) := ⟨2 * x - 1, by omega⟩
  have hEA : ¬(idxA.val = 0 ∨ idxA.val = 2 * N + 1) := by dsimp [idxA]; omega
  have hEB : ¬(idxB.val = 0 ∨ idxB.val = 2 * N + 1) := by dsimp [idxB]; omega
  have hpA : s1Partner N idxA = idxB := by
    have h := s1Partner_val_of_even N idxA hEA (by dsimp [idxA]; omega)
    exact Fin.ext (by dsimp [idxA, idxB] at h ⊢; omega)
  have hpB : s1Partner N idxB = idxA := by
    have h := s1Partner_val_of_odd N idxB hEB (by dsimp [idxB]; omega)
    exact Fin.ext (by dsimp [idxA, idxB] at h ⊢; omega)
  have hAB : idxA ≠ idxB := by
    intro h; have := congrArg Fin.val h; dsimp [idxA, idxB] at this; omega
  have hltA : ¬(idxA.val < 2 * x) := by dsimp [idxA]; omega
  have hltB : idxB.val < 2 * x := by dsimp [idxB]; omega
  by_cases h1 : i = idxA ∧ j = idxB
  · rw [h1.1, h1.2]
    rw [if_neg hEA, if_neg hAB, if_pos hpA.symm, if_pos hltB, if_neg hltA,
        if_pos rfl, if_pos rfl, if_neg hAB, if_neg hAB.symm]
    ring
  · by_cases h2 : i = idxB ∧ j = idxA
    · rw [h2.1, h2.2]
      rw [if_neg hEB, if_neg hAB.symm, if_pos hpB.symm, if_neg hltA, if_pos hltB,
          if_neg hAB.symm, if_neg hAB, if_pos rfl, if_pos rfl]
      ring
    · have hrhs : (if i = idxA then (1 : ℝ) else 0) * (if j = idxB then 1 else 0) -
          (if i = idxB then 1 else 0) * (if j = idxA then 1 else 0) = 0 := by
        split_ifs <;> simp_all
      rw [hrhs, mul_zero]
      by_cases hE : i.val = 0 ∨ i.val = 2 * N + 1
      · rw [if_pos hE]
        by_cases hij : i = j
        · rw [hij, if_pos rfl]; ring
        · rw [if_neg hij]; ring
      · rw [if_neg hE]
        by_cases hij : i = j
        · rw [hij, if_pos rfl]; ring
        · rw [if_neg hij]
          by_cases hjp : j = s1Partner N i
          · rw [if_pos hjp]
            have hsame : (i.val < 2 * x) ↔ (j.val < 2 * x) := by
              have hval := congrArg Fin.val hjp
              by_cases hodd : i.val % 2 = 1
              · have hp := s1Partner_val_of_odd N i hE hodd
                have hneB : i.val ≠ 2 * x - 1 := by
                  intro hEq
                  apply h2
                  refine ⟨Fin.ext hEq, Fin.ext ?_⟩
                  dsimp [idxA]; omega
                omega
              · have hp := s1Partner_val_of_even N i hE hodd
                have hneA : i.val ≠ 2 * x := by
                  intro hEq
                  apply h1
                  refine ⟨Fin.ext hEq, Fin.ext ?_⟩
                  dsimp [idxB]; omega
                omega
            by_cases hi_lt : i.val < 2 * x
            · rw [if_pos (hsame.mp hi_lt), if_pos hi_lt]; ring
            · rw [if_neg (mt hsame.mpr hi_lt), if_neg hi_lt]; ring
          · rw [if_neg hjp]; ring

/-- Symmetric commutator `[𝒮ₓ, S₁⁻¹] = [S₁, 𝒮ₓ]` (eq. `str:Mcomm`). -/
theorem matSx_comm_matS1Inv (N x : ℕ) (c s : ℝ) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    matSx N x * matS1Inv N c s - matS1Inv N c s * matSx N x =
      (2 * s) • (rankOne (stdVec N ⟨2 * x, by omega⟩) (stdVec N ⟨2 * x - 1, by omega⟩) -
                 rankOne (stdVec N ⟨2 * x - 1, by omega⟩) (stdVec N ⟨2 * x, by omega⟩)) := by
  have h := matS1_comm_matSx N x c (-s) hx1 hxN
  unfold matS1Inv
  have hneg : matSx N x * matS1 N c (-s) - matS1 N c (-s) * matSx N x =
      -(matS1 N c (-s) * matSx N x - matSx N x * matS1 N c (-s)) := by abel
  rw [hneg, h, ← neg_smul]
  congr 1; ring

/-- Helper: `((2 : ℝ) ^ k) ^ α = (2 ^ α) ^ k`. -/
private theorem two_pow_rpow (k : ℕ) (α : ℝ) :
    ((2 : ℝ) ^ k) ^ α = ((2 : ℝ) ^ α) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Helper: `(2 : ℝ) ^ m / (2 : ℝ) ^ n = (2 : ℝ) ^ ((m : ℝ) - (n : ℝ))`. -/
private theorem two_pow_div_two_pow (m n : ℕ) :
    (2 : ℝ) ^ m / (2 : ℝ) ^ n = (2 : ℝ) ^ ((m : ℝ) - (n : ℝ)) := by
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]

/-- Helper: `2 ^ (-r) < 1` for `r > 0`. -/
private theorem two_rpow_neg_lt_one {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ (-r) < 1 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hr)

/-- Summability of the weighted dyadic momentum-shell series (`str:Cshell`). -/
theorem summable_dyadic_shell_weighted (j : ℕ) :
    Summable fun ℓ : ℕ => ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) := by
  let a : ℕ → ℝ := fun ℓ =>
    ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)
  have hge : ∀ k : ℕ, a (k + j) = ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-3 / 8 : ℝ)) ^ k := by
    intro k
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left j k)
    simp only [a, min_eq_left hle, max_eq_right hle]
    rw [two_pow_div_two_pow, ← Real.rpow_natCast (2 : ℝ) (k + j),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-3 / 8 : ℝ)) k,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hr1 : (2 : ℝ) ^ (-3 / 8 : ℝ) < 1 := by
    simpa [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by ring] using two_rpow_neg_lt_one (r := 3 / 8) (by norm_num)
  have hsum_tail : Summable (fun k : ℕ => a (k + j)) := by
    simp_rw [hge]
    exact (summable_geometric_of_lt_one (by positivity) hr1).mul_left _
  exact (summable_nat_add_iff j).mp hsum_tail

/-- Dyadic momentum-shell sum bound (Paper 261-P Lemma 2.5(iii), eq. `str:Cshell`):
`∑_{ℓ=0}^∞ (2^ℓ)^{1/8} (min(2^j, 2^ℓ) / max(2^j, 2^ℓ))^{1/2} ≤ 10 · (2^j)^{1/8}`. -/
theorem dyadic_shell_weighted_sum_le (j : ℕ) :
    ∑' ℓ : ℕ, ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤
      10 * ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) := by
  let a : ℕ → ℝ := fun ℓ =>
    ((2 : ℝ) ^ ℓ) ^ (1 / 8 : ℝ) *
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)
  have hge : ∀ k : ℕ, a (k + j) = ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-3 / 8 : ℝ)) ^ k := by
    intro k
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left j k)
    simp only [a, min_eq_left hle, max_eq_right hle]
    rw [two_pow_div_two_pow, ← Real.rpow_natCast (2 : ℝ) (k + j),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-3 / 8 : ℝ)) k,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hlt : ∀ ℓ : ℕ, ℓ < j →
      a ℓ = ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ (j - ℓ) := by
    intro ℓ hℓ
    have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (le_of_lt hℓ)
    simp only [a, min_eq_right hle, max_eq_left hle]
    rw [two_pow_div_two_pow, ← Real.rpow_natCast (2 : ℝ) ℓ,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-5 / 8 : ℝ)) (j - ℓ),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [Nat.cast_sub (le_of_lt hℓ)]; ring
  have hr1 : (2 : ℝ) ^ (-3 / 8 : ℝ) < 1 := by
    simpa [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by ring] using two_rpow_neg_lt_one (r := 3 / 8) (by norm_num)
  have hr2 : (2 : ℝ) ^ (-5 / 8 : ℝ) < 1 := by
    simpa [show (-5 / 8 : ℝ) = -(5 / 8 : ℝ) by ring] using two_rpow_neg_lt_one (r := 5 / 8) (by norm_num)
  have hsum_tail : Summable (fun k : ℕ => a (k + j)) := by
    simp_rw [hge]
    exact (summable_geometric_of_lt_one (by positivity) hr1).mul_left _
  have hsum_a : Summable a := (summable_nat_add_iff j).mp hsum_tail
  change ∑' ℓ : ℕ, a ℓ ≤ 10 * ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)
  rw [← hsum_a.sum_add_tsum_nat_add j]
  have htail_eq : ∑' k : ℕ, a (k + j) =
      ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))⁻¹ := by
    simp_rw [hge]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr1]
  have hhead_le : ∑ ℓ ∈ Finset.range j, a ℓ ≤
      ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * (1 - (2 : ℝ) ^ (-5 / 8 : ℝ))⁻¹ := by
    have h1 : ∑ ℓ ∈ Finset.range j, a ℓ =
        ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) *
          ∑ ℓ ∈ Finset.range j, ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ (j - ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => hlt ℓ (Finset.mem_range.mp hℓ)
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmap : ∑ ℓ ∈ Finset.range j, ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ (j - ℓ) =
        ∑ k ∈ (Finset.range j).image (fun ℓ => j - ℓ), ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ k := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      dsimp only at hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy; omega
    have hsub : ∑ ℓ ∈ Finset.range j, ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ (j - ℓ) ≤
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-5 / 8 : ℝ)) ^ k := by
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
      rw [Finset.mem_range] at hℓ ⊢; omega
    exact hsub.trans ((summable_geometric_of_lt_one (by positivity) hr2).sum_le_tsum
      (Finset.range (j + 1)) (fun _ _ => by positivity) |>.trans
      (le_of_eq (tsum_geometric_of_lt_one (by positivity) hr2)))
  have hb1 : (2 : ℝ) ^ (-3 / 8 : ℝ) ≤ 4 / 5 := by
    have hpow : ((2 : ℝ) ^ (-3 / 8 : ℝ)) ^ (8 : ℕ) ≤ (4 / 5 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) hpow
  have hb2 : (2 : ℝ) ^ (-5 / 8 : ℝ) ≤ 4 / 5 := by
    calc (2 : ℝ) ^ (-5 / 8 : ℝ) ≤ (2 : ℝ) ^ (-3 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ 4 / 5 := hb1
  have hinv1 : (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))⁻¹ ≤ 5 := by
    calc (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))⁻¹ ≤ (1 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 5 := by norm_num
  have hinv2 : (1 - (2 : ℝ) ^ (-5 / 8 : ℝ))⁻¹ ≤ 5 := by
    calc (1 - (2 : ℝ) ^ (-5 / 8 : ℝ))⁻¹ ≤ (1 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 5 := by norm_num
  rw [htail_eq]
  have hcpos : 0 ≤ ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) := by positivity
  nlinarith

/-- Summability of the unweighted dyadic momentum-shell series (`str:Cshell`). -/
theorem summable_dyadic_shell_unweighted (j : ℕ) :
    Summable fun ℓ : ℕ =>
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) := by
  let a : ℕ → ℝ := fun ℓ =>
    (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)
  have hge : ∀ k : ℕ, a (k + j) = ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ k := by
    intro k
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left j k)
    simp only [a, min_eq_left hle, max_eq_right hle]
    rw [two_pow_div_two_pow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) k, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hr : (2 : ℝ) ^ (-1 / 2 : ℝ) < 1 := by
    simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 2) (by norm_num)
  have hsum_tail : Summable (fun k : ℕ => a (k + j)) := by
    have hfun : (fun k : ℕ => a (k + j)) = fun k : ℕ => ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ k := funext hge
    rw [hfun]
    exact summable_geometric_of_lt_one (by positivity) hr
  exact (summable_nat_add_iff j).mp hsum_tail

/-- Unweighted dyadic momentum-shell sum bound (eq. `str:Cshell`):
`∑_{ℓ=0}^∞ (min(2^j, 2^ℓ) / max(2^j, 2^ℓ))^{1/2} ≤ 8`. -/
theorem dyadic_shell_unweighted_sum_le (j : ℕ) :
    ∑' ℓ : ℕ,
      (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ) ≤ 8 := by
  let a : ℕ → ℝ := fun ℓ =>
    (min ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ ℓ)) ^ (1 / 2 : ℝ)
  have hge : ∀ k : ℕ, a (k + j) = ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ k := by
    intro k
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left j k)
    simp only [a, min_eq_left hle, max_eq_right hle]
    rw [two_pow_div_two_pow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) k, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hlt : ∀ ℓ : ℕ, ℓ < j → a ℓ = ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ (j - ℓ) := by
    intro ℓ hℓ
    have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (le_of_lt hℓ)
    simp only [a, min_eq_right hle, max_eq_left hle]
    rw [two_pow_div_two_pow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) (j - ℓ), ← Real.rpow_mul (by norm_num)]
    congr 1; rw [Nat.cast_sub (le_of_lt hℓ)]; ring
  have hr : (2 : ℝ) ^ (-1 / 2 : ℝ) < 1 := by
    simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 2) (by norm_num)
  have hsum_tail : Summable (fun k : ℕ => a (k + j)) := by
    simp_rw [hge]; exact summable_geometric_of_lt_one (by positivity) hr
  have hsum_a : Summable a := (summable_nat_add_iff j).mp hsum_tail
  change ∑' ℓ : ℕ, a ℓ ≤ 8
  rw [← hsum_a.sum_add_tsum_nat_add j]
  have htail : ∑' k : ℕ, a (k + j) = (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ := by
    simp_rw [hge]; exact tsum_geometric_of_lt_one (by positivity) hr
  have hhead : ∑ ℓ ∈ Finset.range j, a ℓ ≤ (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ := by
    have hmap : ∑ ℓ ∈ Finset.range j, a ℓ =
        ∑ k ∈ (Finset.range j).image (fun ℓ => j - ℓ), ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun ℓ hℓ => hlt ℓ (Finset.mem_range.mp hℓ)
      · intro x hx y hy hxy; dsimp only at hxy; rw [Finset.mem_coe, Finset.mem_range] at hx hy; omega
    rw [hmap]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
      ((summable_geometric_of_lt_one (by positivity) hr).sum_le_tsum
        (Finset.range (j + 1)) (fun _ _ => by positivity) |>.trans
        (le_of_eq (tsum_geometric_of_lt_one (by positivity) hr)))
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
    rw [Finset.mem_range] at hℓ ⊢; omega
  have hb : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
    have hpow : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hpow
  have hinv : (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ ≤ 4 := by
    calc (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 4 := by norm_num
  rw [htail]
  linarith

/-- Summability of the `H^{-1/4}` dyadic shell series (`str:BClow`). -/
theorem summable_dyadic_H1_neg_quarter (x : ℝ) :
    Summable fun j : ℕ => (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
      ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) := by
  have hr1 : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
    simpa [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 4) (by norm_num)
  have hr2 : (2 : ℝ) ^ (-1 / 8 : ℝ) < 1 := by
    simpa [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 8) (by norm_num)
  have hrew : (fun j : ℕ => (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ)) =
      fun j : ℕ => x ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j + ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by
    funext j
    rw [add_mul, two_pow_rpow j (-1 / 4 : ℝ)]
    congr 1
    calc ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j
        = ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ j * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j := by rw [two_pow_rpow]
      _ = ((2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j := (mul_pow _ _ j).symm
      _ = ((2 : ℝ) ^ ((1 / 8 : ℝ) + (-1 / 4 : ℝ))) ^ j := by rw [← Real.rpow_add (by norm_num)]
      _ = ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by norm_num
  rw [hrew]
  exact ((summable_geometric_of_lt_one (by positivity) hr1).mul_left _).add
    (summable_geometric_of_lt_one (by positivity) hr2)

/-- Dyadic sum yielding `str:BClow` from `str:Cshell`:
for `x ≥ 1`, `∑_{j=0}^∞ (x^{1/8} + (2^j)^{1/8}) (2^j)^{-1/4} ≤ 20 · x^{1/8}`. -/
theorem dyadic_H1_neg_quarter_sum_le {x : ℝ} (hx : 1 ≤ x) :
    ∑' j : ℕ, (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) *
      ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) ≤ 20 * x ^ (1 / 8 : ℝ) := by
  have hr1 : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
    simpa [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 4) (by norm_num)
  have hr2 : (2 : ℝ) ^ (-1 / 8 : ℝ) < 1 := by
    simpa [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring] using two_rpow_neg_lt_one (r := 1 / 8) (by norm_num)
  have hrew : ∀ j : ℕ,
      (x ^ (1 / 8 : ℝ) + ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ)) * ((2 : ℝ) ^ j) ^ (-1 / 4 : ℝ) =
      x ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j + ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by
    intro j
    rw [add_mul, two_pow_rpow j (-1 / 4 : ℝ)]
    congr 1
    calc ((2 : ℝ) ^ j) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j
        = ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ j * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j := by rw [two_pow_rpow]
      _ = ((2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-1 / 4 : ℝ)) ^ j := (mul_pow _ _ j).symm
      _ = ((2 : ℝ) ^ ((1 / 8 : ℝ) + (-1 / 4 : ℝ))) ^ j := by rw [← Real.rpow_add (by norm_num)]
      _ = ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by norm_num
  simp_rw [hrew]
  rw [Summable.tsum_add
    ((summable_geometric_of_lt_one (by positivity) hr1).mul_left _)
    (summable_geometric_of_lt_one (by positivity) hr2),
    tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) hr1,
    tsum_geometric_of_lt_one (by positivity) hr2]
  have hb2 : (2 : ℝ) ^ (-1 / 8 : ℝ) ≤ 12 / 13 := by
    have hpow : ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ (8 : ℕ) ≤ (12 / 13 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) hpow
  have hb1 : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ 6 / 7 := by
    have hpow : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (6 / 7 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow
  have hinv1 : (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))⁻¹ ≤ 7 := by
    calc (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))⁻¹ ≤ (1 / 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 7 := by norm_num
  have hinv2 : (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))⁻¹ ≤ 13 := by
    calc (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))⁻¹ ≤ (1 / 13 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 13 := by norm_num
  have hx18 : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  nlinarith

/-- Summability of the exponential tail series (`Lemma 4.1(i)–(ii)`). -/
theorem summable_exp_neg_mul_succ {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ => Real.exp (-x * ((m + 1 : ℕ) : ℝ)) := by
  have hrew : (fun m : ℕ => Real.exp (-x * ((m + 1 : ℕ) : ℝ))) =
      fun m : ℕ => Real.exp (-x) * (Real.exp (-x)) ^ m := by
    funext m
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).mul_left _

/-- Elementary exponential series bound (Lemma 4.1(i)–(ii)):
for every `x > 0`, `∑_{m=1}^∞ e^{-x m} ≤ 1 / x`. -/
theorem tsum_exp_neg_mul_succ_le {x : ℝ} (hx : 0 < x) :
    ∑' m : ℕ, Real.exp (-x * ((m + 1 : ℕ) : ℝ)) ≤ 1 / x := by
  have hrew : ∀ m : ℕ, Real.exp (-x * ((m + 1 : ℕ) : ℝ)) =
      Real.exp (-x) * (Real.exp (-x)) ^ m := by
    intro m
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))]
  have h1 : Real.exp (-x) * (1 - Real.exp (-x))⁻¹ = (Real.exp x - 1)⁻¹ := by
    have hne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    rw [Real.exp_neg]
    field_simp [hne]
  rw [h1, one_div]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

end IsingAiryLowerBound.Proofs
