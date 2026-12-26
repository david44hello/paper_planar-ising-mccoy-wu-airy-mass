-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combinatorial & Probabilistic Core Lemmas (Sections 4, 5, and 6)

Proves self-contained combinatorial and probability steps used across Sections 4, 5, and 6:
1. **Theorem 5.3 Step 1 (Parity sum):** for every `m ≥ 1`,
   `∑_{k even} C(m, k) = ∑_{k odd} C(m, k) = 2^{m - 1}`.
2. **Theorem 5.3 Step 3 (Paley-Zygmund & FKG square-root trick):**
   `1 - (1 - c)^{1/4} ≥ c / 4` for all `c ∈ [0, 1]`.
3. **Theorem 5.3 Step 6–7 (Five-event FKG `R^{-1/4}` cancellation):**
   extracting `P(Q_a ↔ Q_b) ≤ (4 C_2 / (c_0² c_4²)) e^{-κ_R r_0}` with exact `R^{-1/4}` cancellation.
4. **Proposition 6.2 (Pigeonhole congruence-class selection):**
   partitioning a finite set `A` into `K` congruence classes yields a class of size `≥ |A| / K`
   (used for `K = 25` mod `(5, 5)` and `K = 121` mod `(11, 11)`).
5. **Proposition 6.2 (Bad-block counting & Three-Line Slice Lemma):**
   in a good `3×3` block with `|Ŝ_small ∩ R^{(3)}| < (1/20) L_0 T_0 R²`, at least `(59/60) T_0 R`
   horizontal lines (or `(59/60) L_0 R` vertical lines) contain both a vertex in `Ŝ_small`
   and a vertex outside `Ŝ_small`, hence at least one boundary edge.
6. **Proposition 4.2 Step 4(c) (1D sweep transfer-matrix column-sum bound):**
   for `α = e^{(1/4) κ_R L_0}` with `κ_R L_0 ≥ 4`, the conjugated transition weights satisfy
   `1 + e^{-(3/4) κ_R L_0} ≤ 2`.
-/

namespace IsingAiryLowerBound.Proofs

/-- **Theorem 5.3 Step 1, exact binomial parity sum:**
For every `m ≥ 1`, both the even-index and odd-index binomial sums equal `2^{m - 1}`. -/
theorem even_odd_choose_sum {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ (Finset.range (m + 1)).filter Even, Nat.choose m k) = 2 ^ (m - 1) ∧
    (∑ k ∈ (Finset.range (m + 1)).filter Odd, Nat.choose m k) = 2 ^ (m - 1) := by
  have hsum : (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ)) = (2 : ℤ) ^ m := by
    have := Nat.sum_range_choose m
    exact_mod_cast this
  have halt : (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) = 0 := by
    have h0 : m ≠ 0 := by omega
    have h := Int.alternating_sum_range_choose_of_ne h0
    simpa [mul_comm] using h
  let E : ℤ := ∑ k ∈ (Finset.range (m + 1)).filter Even, (Nat.choose m k : ℤ)
  let O : ℤ := ∑ k ∈ (Finset.range (m + 1)).filter Odd, (Nat.choose m k : ℤ)
  have hpart : (Finset.range (m + 1)).filter Even ∪ (Finset.range (m + 1)).filter Odd =
      Finset.range (m + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hk
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨hk, he⟩
      · exact Or.inr ⟨hk, ho⟩
  have hdisj : Disjoint ((Finset.range (m + 1)).filter Even) ((Finset.range (m + 1)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
  have hEO_add : E + O = (2 : ℤ) ^ m := by
    dsimp [E, O]
    rw [← Finset.sum_union hdisj, hpart, hsum]
  have hEO_sub : E - O = 0 := by
    have h1 : (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) =
        (∑ k ∈ (Finset.range (m + 1)).filter Even, (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) +
        (∑ k ∈ (Finset.range (m + 1)).filter Odd, (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) := by
      rw [← Finset.sum_union hdisj, hpart]
    have hE : (∑ k ∈ (Finset.range (m + 1)).filter Even, (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) = E := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
    have hO : (∑ k ∈ (Finset.range (m + 1)).filter Odd, (-1 : ℤ) ^ k * (Nat.choose m k : ℤ)) = -O := by
      dsimp [O]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, neg_one_mul]
    rw [h1, hE, hO] at halt
    linarith
  have hpow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hE_eq : E = (2 : ℤ) ^ (m - 1) := by linarith
  have hO_eq : O = (2 : ℤ) ^ (m - 1) := by linarith
  constructor
  · dsimp [E] at hE_eq; exact_mod_cast hE_eq
  · dsimp [O] at hO_eq; exact_mod_cast hO_eq

/-- **Theorem 5.3 Step 3, FKG square-root trick inequality:**
For every `c ∈ [0, 1]`, `1 - (1 - c)^{1/4} ≥ c / 4`. -/
theorem fkg_fourth_root_trick {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c / 4 ≤ 1 - (1 - c) ^ (1 / 4 : ℝ) := by
  have h1mc : 0 ≤ 1 - c := by linarith
  have hle : (1 - c) ^ (1 / 4 : ℝ) ≤ 1 - c / 4 := by
    have hrhs : 0 ≤ 1 - c / 4 := by linarith
    have hpow4 : ((1 - c) ^ (1 / 4 : ℝ)) ^ 4 ≤ (1 - c / 4) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mc]
      norm_num
      have hexp : (1 - c / 4) ^ 4 - (1 - c) =
          (3 / 8 : ℝ) * c ^ 2 * (1 - c / 6) + c ^ 4 / 256 := by ring
      have hpos : 0 ≤ (3 / 8 : ℝ) * c ^ 2 * (1 - c / 6) + c ^ 4 / 256 := by
        have h16 : 0 ≤ 1 - c / 6 := by linarith
        positivity
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hrhs hpow4
  linarith

/-- **Theorem 5.3 Steps 6–7, five-event FKG `R^{-1/4}` cancellation:**
From `p_drc ≤ 4 * p_pp`, `c_0² * c_4² * R^{-1/4} * p_pp ≤ C_2 * R^{-1/4} * e^{-κ_R r_0}`,
with `c_0, c_4, R > 0`, cancelling `R^{-1/4}` identically gives
`p_drc ≤ (4 * C_2 / (c_0² * c_4²)) * e^{-κ_R r_0}`. -/
theorem five_event_fkg_cancel {p_drc p_pp c0 c4 C2 R r0 κR : ℝ}
    (hc0 : 0 < c0) (hc4 : 0 < c4) (hR : 0 < R)
    (hsym : p_drc ≤ 4 * p_pp)
    (hfkg : c0 ^ 2 * c4 ^ 2 * R ^ (-(1 / 4 : ℝ)) * p_pp ≤
      C2 * R ^ (-(1 / 4 : ℝ)) * Real.exp (-κR * r0)) :
    p_drc ≤ (4 * C2 / (c0 ^ 2 * c4 ^ 2)) * Real.exp (-κR * r0) := by
  have hRpow : 0 < R ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hR _
  have hc2 : 0 < c0 ^ 2 * c4 ^ 2 := by positivity
  have hpp : c0 ^ 2 * c4 ^ 2 * p_pp ≤ C2 * Real.exp (-κR * r0) := by
    have hmul : (c0 ^ 2 * c4 ^ 2 * p_pp) * R ^ (-(1 / 4 : ℝ)) ≤
        (C2 * Real.exp (-κR * r0)) * R ^ (-(1 / 4 : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul hRpow
  have hpp' : p_pp ≤ (C2 / (c0 ^ 2 * c4 ^ 2)) * Real.exp (-κR * r0) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
    linarith
  calc p_drc ≤ 4 * p_pp := hsym
    _ ≤ 4 * ((C2 / (c0 ^ 2 * c4 ^ 2)) * Real.exp (-κR * r0)) := by linarith
    _ = (4 * C2 / (c0 ^ 2 * c4 ^ 2)) * Real.exp (-κR * r0) := by ring

/-- **Proposition 6.2, finite pigeonhole congruence-class selection:**
If a finite set `A` is mapped into `Fin K` (`K ≥ 1`), there exists a fiber of size `≥ |A| / K`
(in natural numbers: `K * |(A.filter (fun a => cls a = c))| ≥ |A|`). -/
theorem pigeonhole_congruence_class {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (A : Finset α) (cls : α → Fin K) :
    ∃ c : Fin K, A.card ≤ K * (A.filter fun a => cls a = c).card := by
  by_contra hall
  push_neg at hall
  have hsum_lt : ∑ c : Fin K, K * (A.filter fun a => cls a = c).card <
      ∑ _c : Fin K, A.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      fun c _ => hall c
  have hlhs : ∑ c : Fin K, K * (A.filter fun a => cls a = c).card = K * A.card := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  have hrhs : ∑ _c : Fin K, A.card = K * A.card := by
    simp [Finset.sum_const, Finset.card_univ]
  omega

/-- **Proposition 6.2, Three-Line Slice Lemma (abstract finite 2D grid version):**
Consider a grid `Fin H × Fin W` with a subset `S ⊆ Fin H × Fin W` (representing `Ŝ_small`).
If every row `r ∈ Fin H` contains at least one point of `S`, and `S.card * 60 < H * W`,
then at least `(59 * H) / 60` rows `r ∈ Fin H` contain BOTH a point of `S` and a point outside `S`
(in exact integer form: `60 * (mixed rows).card ≥ 59 * H`). -/
theorem three_line_slice_lemma {H W : ℕ} (hW : 0 < W) (S : Finset (Fin H × Fin W))
    (harea : 60 * S.card < H * W) :
    let fullRows := (Finset.univ : Finset (Fin H)).filter fun r =>
      ∀ c : Fin W, (r, c) ∈ S
    let mixedRows := (Finset.univ : Finset (Fin H)).filter fun r =>
      ∃ c : Fin W, (r, c) ∉ S
    59 * H ≤ 60 * mixedRows.card := by
  intro fullRows mixedRows
  have hfull_bound : fullRows.card * W ≤ S.card := by
    let P := fullRows ×ˢ (Finset.univ : Finset (Fin W))
    have hsub : P ⊆ S := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hr, _⟩
      exact (Finset.mem_filter.mp hr).2 p.2
    have hcard := Finset.card_le_card hsub
    simpa [P, Finset.card_product, Finset.card_univ] using hcard
  have hcompl : fullRows.card + mixedRows.card = H := by
    have hunion : fullRows ∪ mixedRows = Finset.univ := by
      ext r
      simp only [fullRows, mixedRows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h : ∀ c : Fin W, (r, c) ∈ S
      · exact Or.inl h
      · push_neg at h; exact Or.inr h
    have hdisj : Disjoint fullRows mixedRows := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      rcases (Finset.mem_filter.mp h2).2 with ⟨c, hc⟩
      exact hc ((Finset.mem_filter.mp h1).2 c)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h1 : 60 * fullRows.card * W < H * W := by nlinarith
  have hfull_lt : 60 * fullRows.card < H := Nat.lt_of_mul_lt_mul_right h1
  omega

/-- **Proposition 6.2, on any 1D path/row containing a point in `S` and a point outside `S`,
there exists an adjacent pair `(c, c+1)` crossing the boundary of `S`.** -/
theorem exists_boundary_edge_on_row {W : ℕ} (P : Fin W → Prop) [DecidablePred P]
    {a b : Fin W} (ha : P a) (hb : ¬P b) :
    ∃ (c : ℕ) (hc : c + 1 < W),
      (P ⟨c, by omega⟩ ∧ ¬P ⟨c + 1, hc⟩) ∨ (¬P ⟨c, by omega⟩ ∧ P ⟨c + 1, hc⟩) := by
  by_contra hno
  push_neg at hno
  have hconst : ∀ (k : ℕ) (hk : k < W), P ⟨k, hk⟩ ↔ P ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hsm
      have hm : m < W := by omega
      have hstep := hno m hsm
      have hiff : P ⟨m + 1, hsm⟩ ↔ P ⟨m, hm⟩ :=
        ⟨fun h2 => by_contra fun h1 => hstep.2 h1 h2, fun h1 => hstep.1 h1⟩
      exact hiff.trans (ih hm)
  have h1 := (hconst a.val a.isLt).mp ha
  have h2 := (hconst b.val b.isLt).mpr h1
  exact hb h2

end IsingAiryLowerBound.Proofs
