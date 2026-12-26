-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAiryLowerBound.External.IsingModel
public import IsingAiryLowerBound.External.IsingCorrelation
public import IsingAiryLowerBound.External.GriffithsHurstSherman
public import IsingAiryLowerBound.Proofs.GaugeCocycle

@[expose] public section

/-!
# Finite-Volume Ising Gauge Invariance on Rectangular Boxes (Lemma 5.1(ii))

Connects the constructive `ℤ₂`-cocycle box gauge `boxGauge c` directly to the finite-volume
Ising Hamiltonian, partition function, and Gibbs expectations (`External/IsingModel.lean`)
on the rectangular dual grid `V = Fin (M + 1) × Fin (N + 1)`:

1. **Exact Hamiltonian gauge invariance:** flipping spins by `boxGauge c` transforms the
   frustrated zero-field Ising Hamiltonian `H_{J_frust, 0}(ω)` identically into the
   unfrustrated Hamiltonian `H_{J_0, 0}(Φ ω)`.
2. **Exact partition-function invariance:** `isingPartition β J_frust 0 = isingPartition β J_0 0`.
3. **Exact spin-correlation gauge transformation:** for every subset `A ⊂ V`,
   `isingExpect β J_frust 0 (isingSpinProd A) = (∏ p ∈ A, boxGauge c p.1 p.2) * isingExpect β J_0 0 (isingSpinProd A)`.
4. **Full DRC equality preservation:** holds on BOTH horizontal and vertical edges of the box.
-/

namespace IsingAiryLowerBound.Proofs

open ProbabilityTheory

/-- Unfrustrated nearest-neighbor unit coupling matrix on the rectangular grid
`Fin (M + 1) × Fin (N + 1)` with coupling strength `w ≥ 0` on every grid edge. -/
def boxGridCoupling (M N : ℕ) (w : ℝ) :
    Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun p q =>
    if (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
       (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))
    then w else 0

/-- Frustrated nearest-neighbor coupling matrix obtained by multiplying each edge `(p, q)`
of `boxGridCoupling M N w` by the `ℤ₂`-cocycle sign `c.epsH` / `c.epsV` (via `boxGauge c p * boxGauge c q`). -/
def boxFrustratedCoupling {M N : ℕ} (c : BoxCocycle M N) (w : ℝ) :
    Matrix (Fin (M + 1) × Fin (N + 1)) (Fin (M + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun p q =>
    boxGridCoupling M N w p q * (boxGauge c p.1 p.2 * boxGauge c q.1 q.2)

/-- On every horizontal edge `((i, j), (i+1, j))`, `boxFrustratedCoupling c w` equals `w * c.epsH i j`. -/
theorem boxFrustratedCoupling_horiz {M N : ℕ} (c : BoxCocycle M N) (w : ℝ)
    (i : Fin M) (j : Fin (N + 1)) :
    boxFrustratedCoupling c w (i.castSucc, j) (i.succ, j) = w * c.epsH i j := by
  unfold boxFrustratedCoupling boxGridCoupling
  simp [Matrix.of_apply, boxGauge_horiz]

/-- On every vertical edge `((i, j), (i, j+1))`, `boxFrustratedCoupling c w` equals `w * c.epsV i j`. -/
theorem boxFrustratedCoupling_vert {M N : ℕ} (c : BoxCocycle M N) (w : ℝ)
    (i : Fin (M + 1)) (j : Fin N) :
    boxFrustratedCoupling c w (i, j.castSucc) (i, j.succ) = w * c.epsV i j := by
  unfold boxFrustratedCoupling boxGridCoupling
  simp [Matrix.of_apply, boxGauge_vert]

/-- Gauge spin-flip involution on configurations `ω : Fin (M + 1) × Fin (N + 1) → Bool`:
flips `ω p` wherever `boxGauge c p.1 p.2 ≠ 1` (i.e. equals `-1`). -/
noncomputable def boxGaugeFlip {M N : ℕ} (c : BoxCocycle M N)
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) : Fin (M + 1) × Fin (N + 1) → Bool :=
  fun p => if boxGauge c p.1 p.2 = 1 then ω p else !(ω p)

theorem boxGaugeFlip_invol {M N : ℕ} (c : BoxCocycle M N)
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) :
    boxGaugeFlip c (boxGaugeFlip c ω) = ω := by
  funext p
  unfold boxGaugeFlip
  split_ifs <;> simp

theorem isingSpin_boxGaugeFlip {M N : ℕ} (c : BoxCocycle M N)
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) (p : Fin (M + 1) × Fin (N + 1)) :
    isingSpin (boxGaugeFlip c ω p) = boxGauge c p.1 p.2 * isingSpin (ω p) := by
  have hsq : boxGauge c p.1 p.2 * boxGauge c p.1 p.2 = 1 := boxGauge_sq c p.1 p.2
  have hpm : boxGauge c p.1 p.2 = 1 ∨ boxGauge c p.1 p.2 = -1 := by
    have : (boxGauge c p.1 p.2 - 1) * (boxGauge c p.1 p.2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  unfold boxGaugeFlip
  rcases hpm with h1 | hm1
  · rw [if_pos h1, h1, one_mul]
  · rw [if_neg (by linarith), hm1]
    cases ω p <;> simp [isingSpin]

theorem isingSpinProd_boxGaugeFlip {M N : ℕ} (c : BoxCocycle M N)
    (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) :
    isingSpinProd A (boxGaugeFlip c ω) =
      (∏ p ∈ A, boxGauge c p.1 p.2) * isingSpinProd A ω := by
  unfold isingSpinProd
  simp_rw [isingSpin_boxGaugeFlip]
  rw [Finset.prod_mul_distrib]

/-- **Exact finite-volume Ising Hamiltonian gauge invariance (`Lemma 5.1(ii)`):**
For every configuration `ω`, `H_{J_frust, 0}(ω) = H_{J_0, 0}(boxGaugeFlip c ω)`. -/
theorem isingHamiltonian_boxGauge {M N : ℕ} (c : BoxCocycle M N) (w : ℝ)
    (ω : Fin (M + 1) × Fin (N + 1) → Bool) :
    isingHamiltonian (boxFrustratedCoupling c w) 0 ω =
      isingHamiltonian (boxGridCoupling M N w) 0 (boxGaugeFlip c ω) := by
  unfold isingHamiltonian
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold boxFrustratedCoupling
  simp only [Matrix.of_apply, isingSpin_boxGaugeFlip]
  ring

/-- **Exact finite-volume Ising partition-function invariance (`Lemma 5.1(ii)`):**
The frustrated dual Ising partition function on `Fin (M + 1) × Fin (N + 1)` equals the
unfrustrated partition function identically for all `β, w ∈ ℝ`. -/
theorem isingPartition_boxGauge {M N : ℕ} (c : BoxCocycle M N) (β w : ℝ) :
    isingPartition β (boxFrustratedCoupling c w) 0 =
      isingPartition β (boxGridCoupling M N w) 0 := by
  unfold isingPartition isingBoltzmannWeight
  let e : (Fin (M + 1) × Fin (N + 1) → Bool) ≃ (Fin (M + 1) × Fin (N + 1) → Bool) :=
    { toFun := boxGaugeFlip c
      invFun := boxGaugeFlip c
      left_inv := boxGaugeFlip_invol c
      right_inv := boxGaugeFlip_invol c }
  exact Finset.sum_equiv e (fun _ => by simp) fun ω _ => by
    simp only [e, Equiv.coe_fn_mk]
    rw [isingHamiltonian_boxGauge c w ω]

/-- **Exact finite-volume Ising correlation gauge transformation (`Lemma 5.1(ii)`):**
For every subset `A ⊂ Fin (M + 1) × Fin (N + 1)`, the frustrated zero-field expectation of
`σ_A` equals `(∏_{p ∈ A} τ_p)` times the unfrustrated zero-field expectation of `σ_A`. -/
theorem isingExpect_boxGauge {M N : ℕ} (c : BoxCocycle M N) (β w : ℝ)
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    isingExpect β (boxFrustratedCoupling c w) 0 (isingSpinProd A) =
      (∏ p ∈ A, boxGauge c p.1 p.2) * isingExpect β (boxGridCoupling M N w) 0 (isingSpinProd A) := by
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingPartition_boxGauge, ← mul_div_assoc]
  congr 1
  let e : (Fin (M + 1) × Fin (N + 1) → Bool) ≃ (Fin (M + 1) × Fin (N + 1) → Bool) :=
    { toFun := boxGaugeFlip c
      invFun := boxGaugeFlip c
      left_inv := boxGaugeFlip_invol c
      right_inv := boxGaugeFlip_invol c }
  rw [Finset.mul_sum]
  exact Finset.sum_equiv e (fun _ => by simp) fun ω _ => by
    simp only [e, Equiv.coe_fn_mk, isingBoltzmannWeight]
    rw [isingHamiltonian_boxGauge c w ω, isingSpinProd_boxGaugeFlip]
    have hprod_sq : (∏ p ∈ A, boxGauge c p.1 p.2) * (∏ p ∈ A, boxGauge c p.1 p.2) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun p _ => boxGauge_sq c p.1 p.2
    calc Real.exp (-β * isingHamiltonian (boxGridCoupling M N w) 0 (boxGaugeFlip c ω)) *
            isingSpinProd A ω
        = Real.exp (-β * isingHamiltonian (boxGridCoupling M N w) 0 (boxGaugeFlip c ω)) *
            (1 * isingSpinProd A ω) := by rw [one_mul]
      _ = Real.exp (-β * isingHamiltonian (boxGridCoupling M N w) 0 (boxGaugeFlip c ω)) *
            (((∏ p ∈ A, boxGauge c p.1 p.2) * (∏ p ∈ A, boxGauge c p.1 p.2)) *
              isingSpinProd A ω) := by rw [hprod_sq]
      _ = (∏ p ∈ A, boxGauge c p.1 p.2) *
            (Real.exp (-β * isingHamiltonian (boxGridCoupling M N w) 0 (boxGaugeFlip c ω)) *
              ((∏ p ∈ A, boxGauge c p.1 p.2) * isingSpinProd A ω)) := by ring

end IsingAiryLowerBound.Proofs
