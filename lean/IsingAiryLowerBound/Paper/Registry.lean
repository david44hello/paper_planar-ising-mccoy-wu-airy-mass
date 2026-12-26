-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.Defs.RegistryDefs
public import IsingAiryLowerBound

@[expose] public section

/-!
# Proved Registry Interface

Provides complete proofs of the two standalone unconditional theorems declared in
`RegistryChallenge.lean`, importing the tactic-free definitions from
`IsingAiryLowerBound.Defs.RegistryDefs` and directly delegating to the
`IsingAiryLowerBound` library.
-/

namespace IsingAiryLowerBound.Registry

open scoped Real Matrix

private theorem airyA_eq : airyA = IsingAiryLowerBound.airyA := by
  funext n; induction n with
  | zero => rfl
  | succ k ih => simp [airyA, IsingAiryLowerBound.airyA, ih]

private theorem airyB_eq : airyB = IsingAiryLowerBound.airyB := by
  funext n; induction n with
  | zero => rfl
  | succ k ih => simp [airyB, IsingAiryLowerBound.airyB, ih]

private theorem airyAi_eq : airyAi = IsingAiryLowerBound.airyAi := by
  funext x
  simp only [airyAi, IsingAiryLowerBound.airyAi, airyC1, IsingAiryLowerBound.airyC1,
    airyC2, IsingAiryLowerBound.airyC2, airyF, IsingAiryLowerBound.airyF,
    airyG, IsingAiryLowerBound.airyG, airyA_eq, airyB_eq]

private theorem airyFirstZero_eq : airyFirstZero = IsingAiryLowerBound.airyFirstZero := by
  simp only [airyFirstZero, IsingAiryLowerBound.airyFirstZero, airyAi_eq]

private theorem lambda1_eq : lambda1 = IsingAiryLowerBound.lambda1 := by
  simp only [lambda1, IsingAiryLowerBound.lambda1, airyFirstZero_eq,
    M0, IsingAiryLowerBound.M0, kappa, IsingAiryLowerBound.kappa]

private theorem stripTransfer0_eq (N : ℕ) (β : ℝ) :
    stripTransfer0 N β = IsingAiryLowerBound.Proofs.stripTransfer0 N β := by
  ext η₁ η₂
  unfold stripTransfer0 IsingAiryLowerBound.Proofs.stripTransfer0
    IsingAiryLowerBound.Proofs.stripTransferTilde IsingAiryLowerBound.Proofs.stripV2
    IsingAiryLowerBound.Proofs.pinSpin0
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    IsingAiryLowerBound.Proofs.stripV1_apply]
  have h0 : Fin.cons (α := fun _ => Bool) true η₁ ⟨0, Nat.zero_lt_succ N⟩ =
      Fin.cons (α := fun _ => Bool) true η₂ ⟨0, Nat.zero_lt_succ N⟩ := by
    simp [Fin.cons_zero]
  rw [ite_eq_left h0]
  have hprod : (∏ j : Fin N,
      if (Fin.cons (α := fun _ => Bool) true η₁) j.succ =
         (Fin.cons (α := fun _ => Bool) true η₂) j.succ
      then (Real.cosh (IsingAiryLowerBound.betaStar β) : ℂ)
      else (Real.sinh (IsingAiryLowerBound.betaStar β) : ℂ)) =
      (∏ j : Fin N,
        if η₁ j = η₂ j then (Real.cosh (betaStar β) : ℂ) else (Real.sinh (betaStar β) : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.cons_succ, betaStar, IsingAiryLowerBound.betaStar]
  rw [hprod]
  have heq : ∀ η : Fin N → Bool,
      stripRowEnergy η =
      (∑ j : Fin N, IsingAiryLowerBound.Proofs.sBitR (Fin.cons (α := fun _ => Bool) true η j.castSucc) *
        IsingAiryLowerBound.Proofs.sBitR (Fin.cons (α := fun _ => Bool) true η j.succ)) +
      IsingAiryLowerBound.Proofs.sBitR (Fin.cons (α := fun _ => Bool) true η ⟨N, Nat.lt_succ_self N⟩) *
        IsingAiryLowerBound.Proofs.sBitR (Fin.cons (α := fun _ => Bool) true η ⟨0, Nat.zero_lt_succ N⟩) := by
    intro η
    unfold stripRowEnergy boxIsingSpin IsingAiryLowerBound.Proofs.sBitR
    rfl
  rw [← heq η₁, ← heq η₂]

/-- **1D Robin-slice Airy variational lower bound (Case 1 and Case 2, for real `C¹` functions)
and McCoy–Wu rescaling from the proof of Lemma 2.7(i)** (unconditional). -/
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
  rw [airyA_eq, airyB_eq, airyAi_eq, airyFirstZero_eq, lambda1_eq]
  have h := IsingAiryLowerBound.Paper.lemma_2_7
  refine ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1,
    fun x hx => ?_⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [(IsingAiryLowerBound.Proofs.hasDerivAt_airyAi x).deriv]
  exact h.2.1.2.2.2.2.2 x hx

/-- **Finite-`N` free-fermion `(+,+)` strip transfer-matrix diagonalization, exact `π / (3 W R)`
Robin eigenbasis, commutator `[L_N, sgn_x]`, and unconditional dyadic momentum-shell bound
`(str:Sshell)`** (finite-`N` Lemma 2.2(i)–(ii) and parts of Lemma 2.5(ii)–(iii); unconditional). -/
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
  refine ⟨IsingAiryLowerBound.Paper.lemma_2_2.1,
    IsingAiryLowerBound.Paper.lemma_2_2.2.2.1,
    IsingAiryLowerBound.Paper.lemma_2_2.2.2.2.1,
    fun N β hN hβ => ?_,
    IsingAiryLowerBound.Paper.lemma_2_5.2.1,
    IsingAiryLowerBound.Paper.lemma_2_5.2.2.2.2.2.2.2.1⟩
  rw [stripTransfer0_eq]
  exact IsingAiryLowerBound.Paper.lemma_2_2.2.2.2.2 N β hN hβ

end IsingAiryLowerBound.Registry
