-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Klarner Exponential Bound for 8-Connected Lattice Animals

Proves from first principles that the number of 8-connected finite subsets `A ⊂ ℤ²`
containing `(0, 0)` of cardinality `M ≥ 1` is at most `64 ^ M` (via spanning-tree leaf
removal and a closed-walk surjection of length `2(M - 1)` in the 8-regular King's graph),
together with the geometric sum bound over Family 2 animals (`M < M_thr`).
-/

namespace IsingAiryLowerBound.Proofs

/-- The 8 neighbor offsets of the King's graph on `ℤ × ℤ`. -/
def stepDir : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (1, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (-1, 1)
  | ⟨7, _⟩ => (-1, -1)

/-- Opposite step direction (involution reversing a step). -/
def oppDir : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨7, by omega⟩
  | ⟨5, _⟩ => ⟨6, by omega⟩
  | ⟨6, _⟩ => ⟨5, by omega⟩
  | ⟨7, _⟩ => ⟨4, by omega⟩

/-- One step in the King's graph. -/
def moveStep (p : ℤ × ℤ) (d : Fin 8) : ℤ × ℤ :=
  (p.1 + (stepDir d).1, p.2 + (stepDir d).2)

theorem moveStep_opp (p : ℤ × ℤ) (d : Fin 8) :
    moveStep (moveStep p d) (oppDir d) = p := by
  fin_cases d <;> simp [moveStep, stepDir, oppDir]

/-- 8-adjacency on `ℤ × ℤ`. -/
def eightAdj (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

theorem eightAdj_symm {p q : ℤ × ℤ} (h : eightAdj p q) : eightAdj q p := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [abs_sub_comm]; exact h.2.1
  · rw [abs_sub_comm]; exact h.2.2

theorem eightAdj_iff_exists_dir (p q : ℤ × ℤ) :
    eightAdj p q ↔ ∃ d : Fin 8, moveStep p d = q := by
  constructor
  · rintro ⟨hne, hx, hy⟩
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have hdx : q.1 - p.1 = -1 ∨ q.1 - p.1 = 0 ∨ q.1 - p.1 = 1 := by omega
    have hdy : q.2 - p.2 = -1 ∨ q.2 - p.2 = 0 ∨ q.2 - p.2 = 1 := by omega
    rcases hdx with h1 | h1 | h1 <;> rcases hdy with h2 | h2 | h2
    · exact ⟨⟨7, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨1, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨6, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨3, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exfalso; apply hne; ext <;> omega
    · exact ⟨⟨2, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨5, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨0, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
    · exact ⟨⟨4, by omega⟩, by ext <;> simp [moveStep, stepDir] <;> omega⟩
  · rintro ⟨d, rfl⟩
    fin_cases d <;> simp [eightAdj, moveStep, stepDir, Prod.ext_iff]

/-- An 8-walk in `A` from `u` to `v` of given length. -/
inductive EightWalk (A : Finset (ℤ × ℤ)) : ℤ × ℤ → ℤ × ℤ → ℕ → Prop
  | nil {u : ℤ × ℤ} (hu : u ∈ A) : EightWalk A u u 0
  | cons {u v w : ℤ × ℤ} {n : ℕ} (hu : u ∈ A) (hadj : eightAdj u v)
      (hrest : EightWalk A v w n) : EightWalk A u w (n + 1)

theorem EightWalk.mem_left {A : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} {n : ℕ}
    (h : EightWalk A u v n) : u ∈ A := by
  cases h with
  | nil hu => exact hu
  | cons hu _ _ => exact hu

theorem EightWalk.mem_right {A : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} {n : ℕ}
    (h : EightWalk A u v n) : v ∈ A := by
  induction h with
  | nil hu => exact hu
  | cons _ _ _ ih => exact ih

theorem EightWalk.append {A : Finset (ℤ × ℤ)} {u v w : ℤ × ℤ} {n m : ℕ}
    (h1 : EightWalk A u v n) (h2 : EightWalk A v w m) : EightWalk A u w (n + m) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hu hadj _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EightWalk.cons hu hadj (ih h2)

theorem EightWalk.reverse {A : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} {n : ℕ}
    (h : EightWalk A u v n) : EightWalk A v u n := by
  induction h with
  | nil hu => exact EightWalk.nil hu
  | cons hu hadj hrest ih =>
    have hstep : EightWalk A _ _ 1 := EightWalk.cons hrest.mem_left (eightAdj_symm hadj) (EightWalk.nil hu)
    simpa [Nat.add_comm] using ih.append hstep

/-- 8-connectedness of a finite subset `A ⊂ ℤ²`. -/
def IsEightConnected (A : Finset (ℤ × ℤ)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∃ n : ℕ, EightWalk A u v n

/-- Endpoint of following a list of steps from `p`. -/
def walkEnd : ℤ × ℤ → List (Fin 8) → ℤ × ℤ
  | p, [] => p
  | p, d :: ds => walkEnd (moveStep p d) ds

/-- Set of vertices visited by following a list of steps from `p`. -/
def walkVerts : ℤ × ℤ → List (Fin 8) → Finset (ℤ × ℤ)
  | p, [] => {p}
  | p, d :: ds => insert p (walkVerts (moveStep p d) ds)

theorem mem_walkVerts_start (p : ℤ × ℤ) (w : List (Fin 8)) : p ∈ walkVerts p w := by
  cases w <;> simp [walkVerts]

theorem walkEnd_append (p : ℤ × ℤ) (w₁ w₂ : List (Fin 8)) :
    walkEnd p (w₁ ++ w₂) = walkEnd (walkEnd p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => simp [walkEnd]
  | cons d ds ih => simp [walkEnd, ih]

theorem walkVerts_append (p : ℤ × ℤ) (w₁ w₂ : List (Fin 8)) :
    walkVerts p (w₁ ++ w₂) = walkVerts p w₁ ∪ walkVerts (walkEnd p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil =>
    ext x
    simp only [List.nil_append, walkVerts, walkEnd, Finset.mem_union, Finset.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (h | hx)
      · rw [h]; exact mem_walkVerts_start p w₂
      · exact hx
  | cons d ds ih =>
    simp [walkVerts, walkEnd, ih, Finset.insert_union]

/-- If `q ∈ walkVerts p w`, we can split `w = w₁ ++ w₂` with `walkEnd p w₁ = q`. -/
theorem exists_split_of_mem_walkVerts {p q : ℤ × ℤ} {w : List (Fin 8)}
    (hq : q ∈ walkVerts p w) :
    ∃ w₁ w₂ : List (Fin 8), w = w₁ ++ w₂ ∧ walkEnd p w₁ = q := by
  induction w generalizing p with
  | nil =>
    simp [walkVerts] at hq
    exact ⟨[], [], rfl, hq.symm⟩
  | cons d ds ih =>
    simp [walkVerts] at hq
    rcases hq with rfl | hq'
    · exact ⟨[], d :: ds, rfl, rfl⟩
    · rcases ih hq' with ⟨w₁, w₂, hcat, hend⟩
      exact ⟨d :: w₁, w₂, by simp [hcat], by simp [walkEnd, hend]⟩

/-- Removing a vertex of maximum shortest-path distance from root `r` preserves 8-connectedness. -/
private theorem exists_leaf_erase {A : Finset (ℤ × ℤ)} {r : ℤ × ℤ}
    (hr : r ∈ A) (hconn : IsEightConnected A) (hcard : 2 ≤ A.card) :
    ∃ v ∈ A, v ≠ r ∧ (∃ p ∈ A.erase v, eightAdj p v) ∧ IsEightConnected (A.erase v) := by
  classical
  -- Shortest-path distance from `r` to each `u ∈ A`
  have hex_dist : ∀ u : ℤ × ℤ, u ∈ A → ∃ n : ℕ, EightWalk A r u n := fun u hu => hconn r hr u hu
  let dist : ℤ × ℤ → ℕ := fun u =>
    if h : u ∈ A then Nat.find (hex_dist u h) else 0
  have hdist_spec : ∀ u (hu : u ∈ A), EightWalk A r u (dist u) := by
    intro u hu
    simp only [dist, dif_pos hu]
    exact Nat.find_spec (hex_dist u hu)
  have hdist_min : ∀ u (hu : u ∈ A) n, EightWalk A r u n → dist u ≤ n := by
    intro u hu n hw
    simp only [dist, dif_pos hu]
    exact Nat.find_min' (hex_dist u hu) hw
  have hdist_r : dist r = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min r hr 0 (EightWalk.nil hr))
  -- Choose `v ∈ A` maximizing `dist`
  have hne : A.Nonempty := ⟨r, hr⟩
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A dist hne
  have hv_ne_r : v ≠ r := by
    intro hvr
    have hgt : ∃ u ∈ A, u ≠ r := by
      have h1 : 1 < A.card := by omega
      rcases Finset.exists_mem_ne h1 r with ⟨u, hu, hur⟩
      exact ⟨u, hu, hur⟩
    rcases hgt with ⟨u, huA, hur⟩
    have hdu : dist u ≤ dist v := hvmax u huA
    rw [hvr, hdist_r] at hdu
    have hwalk0 : EightWalk A r u 0 := by
      have := hdist_spec u huA
      rwa [Nat.eq_zero_of_le_zero hdu] at this
    cases hwalk0
    exact hur rfl
  -- Helper: any walk of length `m` from `r` to `u` avoiding `v` when `dist u ≤ m` and `m < dist v`
  -- More directly: a shortest walk from `r` to `u ∈ A.erase v` never visits `v`!
  have hwalk_no_v : ∀ {m : ℕ} {u : ℤ × ℤ} (hw : EightWalk A r u m),
      u ≠ v → m ≤ dist u → EightWalk (A.erase v) r u m := by
    intro m
    induction m with
    | zero =>
      intro u hw huv _
      cases hw with
      | nil hr' => exact EightWalk.nil (Finset.mem_erase.mpr ⟨hv_ne_r.symm, hr'⟩)
    | succ k ih =>
      intro u hw huv hle
      -- Reverse `hw` to peel off the last step `p → u`
      have hrev := hw.reverse
      cases hrev with
      | @cons _ p _ _ hu hadj hrest =>
        have hwp : EightWalk A r p k := hrest.reverse
        have hpA : p ∈ A := hwp.mem_right
        have hdp_le : dist p ≤ k := hdist_min p hpA k hwp
        have hdu_ge : dist u ≤ k + 1 := hdist_min u hu (k + 1) hw
        have hdp_eq : dist p = k := by
          by_contra hne_k
          have hlt : dist p < k := lt_of_le_of_ne hdp_le hne_k
          have hshort : EightWalk A r u (dist p + 1) :=
            (hdist_spec p hpA).append
              (EightWalk.cons hpA (eightAdj_symm hadj) (EightWalk.nil hu))
          have := hdist_min u hu (dist p + 1) hshort
          omega
        have hp_ne_v : p ≠ v := by
          intro hpv
          have hmax_u : dist u ≤ dist v := hvmax u hu
          rw [← hpv, hdp_eq] at hmax_u
          omega
        have hwp' : EightWalk (A.erase v) r p k := ih hwp hp_ne_v (le_of_eq hdp_eq.symm)
        have hstep : EightWalk (A.erase v) p u 1 :=
          EightWalk.cons (Finset.mem_erase.mpr ⟨hp_ne_v, hpA⟩) (eightAdj_symm hadj)
            (EightWalk.nil (Finset.mem_erase.mpr ⟨huv, hu⟩))
        exact hwp'.append hstep
  -- Find a parent `p ∈ A.erase v` adjacent to `v`
  have hdv_pos : 0 < dist v := by
    by_contra h0
    have h0' : dist v = 0 := by omega
    have hw0 := hdist_spec v hvA
    rw [h0'] at hw0
    cases hw0
    exact hv_ne_r rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hdv_pos)
  have hrev_v := (hdist_spec v hvA).reverse
  rw [hk] at hrev_v
  cases hrev_v with
  | @cons _ p _ _ hv hadj hrest =>
    have hpA : p ∈ A := hrest.mem_left
    have hp_ne_v : p ≠ v := hadj.1.symm
    refine ⟨v, hvA, hv_ne_r, ⟨p, Finset.mem_erase.mpr ⟨hp_ne_v, hpA⟩, eightAdj_symm hadj⟩, ?_⟩
    intro x hx y hy
    have hxA : x ∈ A := Finset.mem_of_mem_erase hx
    have hyA : y ∈ A := Finset.mem_of_mem_erase hy
    have hwx : EightWalk (A.erase v) r x (dist x) :=
      hwalk_no_v (hdist_spec x hxA) (Finset.ne_of_mem_erase hx) le_rfl
    have hwy : EightWalk (A.erase v) r y (dist y) :=
      hwalk_no_v (hdist_spec y hyA) (Finset.ne_of_mem_erase hy) le_rfl
    exact ⟨dist x + dist y, hwx.reverse.append hwy⟩

/-- Every 8-connected finite set `A` with `(0, 0) ∈ A` and `A.card = M ≥ 1` is the vertex set
of a closed 8-walk of length `2 * (M - 1)` starting and ending at `(0, 0)`. -/
theorem exists_closed_walk_of_eightConnected (M : ℕ) (hM : 1 ≤ M) :
    ∀ A : Finset (ℤ × ℤ), (0, 0) ∈ A → A.card = M → IsEightConnected A →
      ∃ w : List (Fin 8), w.length = 2 * (M - 1) ∧
        walkEnd (0, 0) w = (0, 0) ∧ walkVerts (0, 0) w = A := by
  induction M with
  | zero => omega
  | succ k ih =>
    intro A h0 hcard hconn
    cases k with
    | zero =>
      refine ⟨[], by simp, rfl, ?_⟩
      have hsub : {(0, 0)} ⊆ A := Finset.singleton_subset_iff.mpr h0
      have hEq : {(0, 0)} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      simpa [walkVerts] using hEq
    | succ m =>
      have hcard2 : 2 ≤ A.card := by omega
      obtain ⟨v, hvA, hv0, ⟨p, hpErase, hadj⟩, hconn'⟩ := exists_leaf_erase h0 hconn hcard2
      have h0' : (0, 0) ∈ A.erase v := Finset.mem_erase.mpr ⟨hv0.symm, h0⟩
      have hcard' : (A.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hvA, hcard]; omega
      obtain ⟨w', hlen', hend', hverts'⟩ := ih (by omega) (A.erase v) h0' hcard' hconn'
      have hp_mem : p ∈ walkVerts (0, 0) w' := by rwa [hverts']
      obtain ⟨w₁, w₂, hcat, hend₁⟩ := exists_split_of_mem_walkVerts hp_mem
      obtain ⟨d, hd⟩ := (eightAdj_iff_exists_dir p v).mp hadj
      let w : List (Fin 8) := w₁ ++ [d, oppDir d] ++ w₂
      refine ⟨w, ?_, ?_, ?_⟩
      · simp only [w, List.length_append, List.length_cons, List.length_nil]
        have hlen12 : w₁.length + w₂.length = 2 * m := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          omega
        omega
      · simp only [w, walkEnd_append, walkEnd, hend₁, moveStep_opp]
        rw [← hend₁, ← walkEnd_append, ← hcat, hend']
      · simp only [w, walkVerts_append, walkEnd_append, walkEnd, hend₁, moveStep_opp]
        have hdetour : walkVerts p [d, oppDir d] = {p, v} := by
          ext x
          change x ∈ insert p (insert (moveStep p d) {moveStep (moveStep p d) (oppDir d)}) ↔
            x ∈ ({p, v} : Finset (ℤ × ℤ))
          rw [moveStep_opp, hd]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hdetour]
        have horig : walkVerts (0, 0) w₁ ∪ walkVerts p w₂ = A.erase v := by
          rw [← hend₁, ← walkVerts_append, ← hcat, hverts']
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hx | rfl | rfl) | hx)
          · exact Finset.mem_of_mem_erase (horig ▸ Finset.mem_union_left _ hx)
          · exact Finset.mem_of_mem_erase hpErase
          · exact hvA
          · exact Finset.mem_of_mem_erase (horig ▸ Finset.mem_union_right _ hx)
        · intro hx
          by_cases hxv : x = v
          · left; right; right; exact hxv
          · have hxE : x ∈ A.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
            rw [← horig, Finset.mem_union] at hxE
            rcases hxE with hx1 | hx2
            · left; left; exact hx1
            · right; exact hx2

/-- Concrete finite set of all rooted 8-connected lattice animals of size `M ≥ 1`
(image of all closed 8-walks of length `2(M - 1)` filtered by cardinality `M` and connectedness). -/
noncomputable def rootedEightAnimals (M : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  open Classical in
  ((Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).image
    (fun f => walkVerts (0, 0) (List.ofFn f))).filter
    (fun A => A.card = M ∧ (0, 0) ∈ A ∧ IsEightConnected A)

theorem mem_rootedEightAnimals_iff {M : ℕ} (hM : 1 ≤ M) (A : Finset (ℤ × ℤ)) :
    A ∈ rootedEightAnimals M ↔ A.card = M ∧ (0, 0) ∈ A ∧ IsEightConnected A := by
  classical
  unfold rootedEightAnimals
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨hcard, h0, hconn⟩
    refine ⟨?_, hcard, h0, hconn⟩
    rw [Finset.mem_image]
    obtain ⟨w, hlen, _, hverts⟩ := exists_closed_walk_of_eightConnected M hM A h0 hcard hconn
    refine ⟨fun i => w.get ⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
    have hof : List.ofFn (fun i : Fin (2 * (M - 1)) => w.get ⟨i.val, by omega⟩) = w := by
      refine List.ext_get (by simp [hlen]) ?_
      intro n h1 h2
      simp
    rw [hof, hverts]

/-- **Klarner's exponential bound** for 8-connected lattice animals (`C₀ = 64`):
for every `M ≥ 1`, `#(rootedEightAnimals M) ≤ 64 ^ M`. -/
theorem card_rootedEightAnimals_le (M : ℕ) :
    (rootedEightAnimals M).card ≤ 64 ^ M := by
  classical
  unfold rootedEightAnimals
  have h1 : (Finset.filter (fun A => A.card = M ∧ (0, 0) ∈ A ∧ IsEightConnected A)
      ((Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).image
        (fun f => walkVerts (0, 0) (List.ofFn f)))).card ≤
      ((Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).image
        (fun f => walkVerts (0, 0) (List.ofFn f))).card :=
    Finset.card_filter_le _ _
  have h2 : ((Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).image
        (fun f => walkVerts (0, 0) (List.ofFn f))).card ≤
      (Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).card :=
    Finset.card_image_le
  have h3 : (Finset.univ : Finset (Fin (2 * (M - 1)) → Fin 8)).card = 8 ^ (2 * (M - 1)) := by
    simp
  have h4 : 8 ^ (2 * (M - 1)) ≤ 64 ^ M := by
    calc 8 ^ (2 * (M - 1)) = (8 ^ 2) ^ (M - 1) := by rw [pow_mul]
      _ = 64 ^ (M - 1) := by norm_num
      _ ≤ 64 ^ M := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le M 1)
  exact (h1.trans h2).trans (h3.le.trans h4)

/-- Geometric sum bound over Family 2 animals (`M < K`): `∑_{M < K} C₀^M ≤ C₀^K` for `C₀ ≥ 2`. -/
theorem geom_sum_animals_le {C0 : ℝ} (hC0 : 2 ≤ C0) (K : ℕ) :
    ∑ M ∈ Finset.range K, C0 ^ M ≤ C0 ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpos : 0 ≤ C0 ^ k := by positivity
    nlinarith

end IsingAiryLowerBound.Proofs
