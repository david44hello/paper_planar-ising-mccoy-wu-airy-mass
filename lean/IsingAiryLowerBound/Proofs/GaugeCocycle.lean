-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# $\mathbb{Z}_2$-Cocycle Gauge Invariance on Simply Connected Boxes (Lemma 5.1)

Proves the exact finite-graph cohomology and gauge-invariance core of Paper 261-P Lemma 5.1(ii):
- On any rectangular dual grid `Fin (M + 1) × Fin (N + 1)`, every `ℤ₂`-valued 1-cocycle
  `(εH, εV)` (taking values in `{±1}`) whose product around every unit plaquette equals `1`
  is **exact**: there exists a gauge function `τ : Fin (M + 1) × Fin (N + 1) → ℝ` taking values
  in `{±1}` such that `τ(i, j) * τ(i+1, j) = εH(i, j)` and `τ(i, j) * τ(i, j+1) = εV(i, j)`
  on every horizontal and vertical edge of the box.
- Defining `σ̃₁ := τ * σ₁` simultaneously eliminates all frustrated couplings
  `ε_e * σ₁(u) * σ₁(v) = σ̃₁(u) * σ̃₁(v)` AND leaves the dual DRC edge indicator
  `σ₁(u) = ε_e * σ₁(v) ↔ σ̃₁(u) = σ̃₁(v)` identically unchanged.
-/

namespace IsingAiryLowerBound.Proofs

/-- A `ℤ₂`-valued 1-cocycle on the rectangular grid `Fin (M + 1) × Fin (N + 1)`. -/
structure BoxCocycle (M N : ℕ) where
  epsH : Fin M → Fin (N + 1) → ℝ
  epsV : Fin (M + 1) → Fin N → ℝ
  epsH_sq : ∀ i j, epsH i j * epsH i j = 1
  epsV_sq : ∀ i j, epsV i j * epsV i j = 1
  /-- Zero coboundary (flatness) on every unit plaquette `(i, j) × (i+1, j+1)`. -/
  plaquette : ∀ (i : Fin M) (j : Fin N),
    epsH i j.castSucc * epsV i.succ j * epsH i j.succ * epsV i.castSucc j = 1

/-- Constructive gauge potential `τ(i, j)` defined along the L-shaped path
`(0, 0) → (i, 0) → (i, j)` in the box `Fin (M + 1) × Fin (N + 1)`. -/
def boxGauge {M N : ℕ} (c : BoxCocycle M N) (i : Fin (M + 1)) (j : Fin (N + 1)) : ℝ :=
  (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
  (∏ b : Fin N with b.val < j.val, c.epsV i b)

theorem boxGauge_sq {M N : ℕ} (c : BoxCocycle M N) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    boxGauge c i j * boxGauge c i j = 1 := by
  unfold boxGauge
  have hH : (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
      (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => c.epsH_sq a _
  have hV : (∏ b : Fin N with b.val < j.val, c.epsV i b) *
      (∏ b : Fin N with b.val < j.val, c.epsV i b) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun b _ => c.epsV_sq i b
  calc ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
        (∏ b : Fin N with b.val < j.val, c.epsV i b)) *
       ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
        (∏ b : Fin N with b.val < j.val, c.epsV i b))
      = ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
         (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩)) *
        ((∏ b : Fin N with b.val < j.val, c.epsV i b) *
         (∏ b : Fin N with b.val < j.val, c.epsV i b)) := by ring
    _ = 1 * 1 := by rw [hH, hV]
    _ = 1 := one_mul 1

private theorem prod_filter_lt_succ {K : ℕ} (f : Fin K → ℝ) (k : Fin K) :
    (∏ a : Fin K with a.val < k.succ.val, f a) =
      (∏ a : Fin K with a.val < k.castSucc.val, f a) * f k := by
  have hset : (Finset.univ.filter fun a : Fin K => a.val < k.succ.val) =
      insert k (Finset.univ.filter fun a : Fin K => a.val < k.castSucc.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro h
      by_cases heq : a = k
      · exact Or.inl heq
      · right
        have hne : a.val ≠ k.val := fun hval => heq (Fin.ext hval)
        omega
    · rintro (rfl | h) <;> omega
  have hnotmem : k ∉ (Finset.univ.filter fun a : Fin K => a.val < k.castSucc.val) := by
    simp [Fin.val_castSucc]
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

/-- Vertical edge exactness: `τ(i, j) * τ(i, j+1) = εV(i, j)`. -/
theorem boxGauge_vert {M N : ℕ} (c : BoxCocycle M N) (i : Fin (M + 1)) (j : Fin N) :
    boxGauge c i j.castSucc * boxGauge c i j.succ = c.epsV i j := by
  unfold boxGauge
  rw [prod_filter_lt_succ (c.epsV i) j]
  have hH : (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
      (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => c.epsH_sq a _
  have hV : (∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b) *
      (∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun b _ => c.epsV_sq i b
  calc ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
        (∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b)) *
       ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
        ((∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b) * c.epsV i j))
      = ((∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
         (∏ a : Fin M with a.val < i.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩)) *
        ((∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b) *
         (∏ b : Fin N with b.val < j.castSucc.val, c.epsV i b)) * c.epsV i j := by ring
    _ = 1 * 1 * c.epsV i j := by rw [hH, hV]
    _ = c.epsV i j := by ring

/-- Horizontal edge exactness: `τ(i, j) * τ(i+1, j) = εH(i, j)`. -/
theorem boxGauge_horiz {M N : ℕ} (c : BoxCocycle M N) (i : Fin M) (j : Fin (N + 1)) :
    boxGauge c i.castSucc j * boxGauge c i.succ j = c.epsH i j := by
  induction j using Fin.induction with
  | zero =>
    unfold boxGauge
    have hV0 : ∀ k : Fin (M + 1), (∏ b : Fin N with b.val < (0 : Fin (N + 1)).val, c.epsV k b) = 1 := by
      intro k
      have hempty : (Finset.univ.filter fun b : Fin N => b.val < (0 : Fin (N + 1)).val) = ∅ := by
        ext b; simp
      rw [hempty, Finset.prod_empty]
    rw [hV0, hV0, mul_one, mul_one, prod_filter_lt_succ (fun a => c.epsH a ⟨0, Nat.zero_lt_succ N⟩) i]
    have hH : (∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
        (∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun a _ => c.epsH_sq a _
    calc (∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
         ((∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
          c.epsH i ⟨0, Nat.zero_lt_succ N⟩)
        = ((∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩) *
           (∏ a : Fin M with a.val < i.castSucc.val, c.epsH a ⟨0, Nat.zero_lt_succ N⟩)) *
          c.epsH i ⟨0, Nat.zero_lt_succ N⟩ := by ring
      _ = 1 * c.epsH i ⟨0, Nat.zero_lt_succ N⟩ := by rw [hH]
      _ = c.epsH i 0 := by rw [one_mul]; rfl
  | succ k ih =>
    have hv1 := boxGauge_vert c i.castSucc k
    have hv2 := boxGauge_vert c i.succ k
    have hpl := c.plaquette i k
    have hsq1 := boxGauge_sq c i.castSucc k.castSucc
    have hsq2 := boxGauge_sq c i.succ k.castSucc
    have heHsq := c.epsH_sq i k.succ
    have heV1sq := c.epsV_sq i.castSucc k
    have heV2sq := c.epsV_sq i.succ k
    have hstep : boxGauge c i.castSucc k.succ * boxGauge c i.succ k.succ =
        c.epsH i k.castSucc * c.epsV i.succ k * c.epsV i.castSucc k := by
      calc boxGauge c i.castSucc k.succ * boxGauge c i.succ k.succ
          = (boxGauge c i.castSucc k.castSucc * boxGauge c i.castSucc k.castSucc) *
            (boxGauge c i.succ k.castSucc * boxGauge c i.succ k.castSucc) *
            (boxGauge c i.castSucc k.succ * boxGauge c i.succ k.succ) := by
              rw [hsq1, hsq2]; ring
        _ = (boxGauge c i.castSucc k.castSucc * boxGauge c i.succ k.castSucc) *
            (boxGauge c i.succ k.castSucc * boxGauge c i.succ k.succ) *
            (boxGauge c i.castSucc k.castSucc * boxGauge c i.castSucc k.succ) := by ring
        _ = c.epsH i k.castSucc * c.epsV i.succ k * c.epsV i.castSucc k := by
              rw [ih, hv1, hv2]
    rw [hstep]
    calc c.epsH i k.castSucc * c.epsV i.succ k * c.epsV i.castSucc k
        = (c.epsH i k.castSucc * c.epsV i.succ k * c.epsH i k.succ * c.epsV i.castSucc k) *
          c.epsH i k.succ := by
            have := heHsq
            calc c.epsH i k.castSucc * c.epsV i.succ k * c.epsV i.castSucc k
                = c.epsH i k.castSucc * c.epsV i.succ k * c.epsV i.castSucc k *
                  (c.epsH i k.succ * c.epsH i k.succ) := by rw [this, mul_one]
              _ = (c.epsH i k.castSucc * c.epsV i.succ k * c.epsH i k.succ * c.epsV i.castSucc k) *
                  c.epsH i k.succ := by ring
      _ = 1 * c.epsH i k.succ := by rw [hpl]
      _ = c.epsH i k.succ := one_mul _

/-- **Lemma 5.1(ii)(a)-(b), gauge transformation invariance:**
For any spins `σ_u, σ_v ∈ {±1}` and gauge signs `τ_u, τ_v, ε ∈ {±1}` with `τ_u * τ_v = ε`,
setting `σ̃_u = τ_u * σ_u` and `σ̃_v = τ_v * σ_v` simultaneously:
(a) eliminates frustration: `ε * σ_u * σ_v = σ̃_u * σ̃_v`, and
(b) preserves the DRC edge indicator: `σ̃_u = σ̃_v ↔ σ_u = ε * σ_v`. -/
theorem gauge_eliminates_frustration_and_preserves_drc
    {su sv tu tv eps : ℝ}
    (htu : tu * tu = 1) (htv : tv * tv = 1) (heps : tu * tv = eps) :
    eps * su * sv = (tu * su) * (tv * sv) ∧
    (tu * su = tv * sv ↔ su = eps * sv) := by
  constructor
  · rw [← heps]; ring
  · constructor
    · intro h
      calc su = (tu * tu) * su := by rw [htu, one_mul]
        _ = tu * (tu * su) := by ring
        _ = tu * (tv * sv) := by rw [h]
        _ = (tu * tv) * sv := by ring
        _ = eps * sv := by rw [heps]
    · intro h
      rw [h, ← heps]
      calc tu * (tu * tv * sv) = (tu * tu) * (tv * sv) := by ring
        _ = 1 * (tv * sv) := by rw [htu]
        _ = tv * sv := one_mul _

end IsingAiryLowerBound.Proofs
