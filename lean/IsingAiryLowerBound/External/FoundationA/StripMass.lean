module
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import IsingAiryLowerBound.External.FoundationA.StripLaw

/-! For a genuine interacting strip the first excited eigenvalue is positive.
At zero cross interaction the centered operator may vanish, so we use the
logarithmic rate only after proving that its argument is positive. -/
@[expose] public section
open Finset
open scoped Matrix
noncomputable section
namespace TransferGap.Strip

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι] (s : Strip α ι)

/-- The strength of at least one cross interaction is positive, and its feature varies. -/
def Interacting : Prop := ∃ i a b, 0 < s.J i ∧ s.x i a ≠ s.x i b

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem strict_minor {i : ι} {a b : α} (hi : 0 < s.J i) (hab : s.x i a ≠ s.x i b) :
    s.V a b * s.V b a < s.V a a * s.V b b := by
  have hh : (∑ j, s.J j * s.x j a * s.x j b) + (∑ j, s.J j * s.x j b * s.x j a) <
      (∑ j, s.J j * s.x j a * s.x j a) + (∑ j, s.J j * s.x j b * s.x j b) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · nlinarith [mul_nonneg (s.J_nonneg j) (sq_nonneg (s.x j a - s.x j b))]
    · nlinarith [mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))]
  have hp := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hh)
    (mul_pos (mul_pos (s.weight_pos a) (s.weight_pos b)) (mul_pos (s.weight_pos b) (s.weight_pos a)))
  rw [Real.exp_add, Real.exp_add] at hp
  simp only [V_apply]
  convert hp using 1 <;> ring

private theorem transition_independent (hz : ‖s.centered‖ = 0) (a b : α) :
    s.P a b = s.π b := by
  have he := s.rowCov_mixed (Pi.single a 1) (Pi.single b 1) 1
  rw [hz, pow_one, mul_zero, abs_nonpos_iff] at he
  simp only [rowCov, pow_one, Matrix.mulVec_single_one, Pi.single_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_one, Finset.sum_ite_eq', mem_univ, ite_true] at he
  exact mul_left_cancel₀ (s.π_pos a).ne' (sub_eq_zero.mp he)

theorem norm_centered_pos (hi : s.Interacting) : 0 < ‖s.centered‖ := by
  by_contra! h
  have hz := le_antisymm h (norm_nonneg _)
  have hV (a b : α) : s.V a b = s.eigenvalue topEigIdx * s.w a * s.w b := by
    have he := s.transition_independent hz a b
    rw [s.P_apply, div_eq_iff (mul_ne_zero s.top_pos.ne' (s.w_ne_zero _)), π] at he
    apply mul_right_cancel₀ (s.w_ne_zero b)
    rw [he]
    ring
  obtain ⟨i,a,b,hj,hab⟩ := hi
  have hs := s.strict_minor hj hab
  simp only [hV] at hs
  linarith

/-- The exact largest non-vacuum eigenvalue, rather than an upper bound on it. -/
theorem exists_second (hi : s.Interacting) :
    ∃ j : CenteredIndex α, s.ratio j = ‖s.centered‖ ∧
      ∀ k : CenteredIndex α, s.eigenvalue k.val ≤ s.eigenvalue j.val := by
  obtain ⟨i,a,b,_,hh⟩ := hi
  have hab : a ≠ b := fun h => hh (congrArg (s.x i) h)
  have hn : (univ : Finset (CenteredIndex α)).Nonempty := by
    by_cases ha : a = topEigIdx
    · exact ⟨⟨b, fun h => hab (ha.trans h.symm)⟩, mem_univ _⟩
    · exact ⟨⟨a, ha⟩, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ s.ratio hn
  refine ⟨j,le_antisymm (s.ratio_mem_Icc j).2 ?_,fun k => ?_⟩
  · rw [s.norm_centered, pi_norm_le_iff_of_nonneg (s.ratio_nonneg j)]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (s.ratio_nonneg k)]
    exact hj k (mem_univ _)
  · exact (div_le_div_iff_of_pos_right s.top_pos).mp (hj k (mem_univ _))

def mass (R : ℝ) : ℝ := -R * Real.log ‖s.centered‖

theorem mass_pos (hi : s.Interacting) {R : ℝ} (hR : 0 < R) : 0 < s.mass R :=
  mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR)
    (Real.log_neg (s.norm_centered_pos hi) s.norm_centered_lt_one)

theorem physical_decay (hi : s.Interacting) {R : ℝ} (hR : 0 < R)
    (f g : α → ℝ) (n : ℕ) :
    |s.rowCov f g n| ≤ ‖s.embed f‖ * ‖s.embed g‖ * Real.exp (-s.mass R * (n / R)) := by
  have he : -s.mass R * (n / R) = (n : ℝ) * Real.log ‖s.centered‖ := by
    rw [mass]
    field_simp
  rw [he, Real.exp_natCast_mul, Real.exp_log (s.norm_centered_pos hi)]
  exact s.rowCov_mixed f g n

theorem isingRow_interacting {I : Type*} [Fintype I] (K : I → I → ℝ) (g J : I → ℝ)
    (hJ : ∀ i, 0 ≤ J i) {i : I} (hi : 0 < J i) :
    (isingRow K g J hJ).Interacting := by
  refine ⟨i,fun _ => false, fun _ => true,hi,?_⟩
  change LatticeGibbs.spin false ≠ LatticeGibbs.spin true
  norm_num [LatticeGibbs.spin]

end TransferGap.Strip
end
