import Target

open scoped BigOperators Matrix.Norms.Operator
open Filter

private def Mirror.survival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) (i : ι) : ℝ :=
  ∑ j, (Q ^ n) i j

private theorem Mirror.survival_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) (i : ι) :
    Mirror.survival Q (n + 1) i = ∑ j, Q i j * Mirror.survival Q n j := by
  simp only [Mirror.survival, pow_succ', Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem Mirror.escape_in_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (rank : ι → ℕ)
    (hnonneg : ∀ i j, 0 ≤ Q i j) (hsub : ∀ i, ∑ j, Q i j ≤ 1)
    (hpos : ∀ i, 0 < rank i)
    (hboundary : ∀ i, rank i = 1 → ∑ j, Q i j < 1)
    (hstep : ∀ i, 1 < rank i → ∃ j, rank j + 1 = rank i ∧ 0 < Q i j)
    (n : ℕ) (i : ι) (hi : rank i ≤ n) : Mirror.survival Q n i < 1 := by
  have hle : ∀ n i, Mirror.survival Q n i ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro i
      simp [Mirror.survival, Matrix.one_apply]
    | succ m ih =>
      intro i
      rw [Mirror.survival_succ]
      calc
        (∑ j, Q i j * Mirror.survival Q m j) ≤ ∑ j, Q i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hnonneg i j)
        _ ≤ 1 := by simpa only [mul_one] using hsub i
  induction n generalizing i with
  | zero => exact (not_lt_of_ge hi (hpos i)).elim
  | succ n ih =>
    rw [Mirror.survival_succ]
    by_cases h : rank i = 1
    · calc
        (∑ j, Q i j * Mirror.survival Q n j) ≤ ∑ j, Q i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle n j) (hnonneg i j)
        _ < 1 := by simpa only [mul_one] using hboundary i h
    · obtain ⟨j, hr, hj⟩ := hstep i (by have := hpos i; omega)
      have hlt : Mirror.survival Q n j < 1 := ih j (by omega)
      calc
        (∑ k, Q i k * Mirror.survival Q n k) < ∑ k, Q i k * 1 :=
          Finset.sum_lt_sum
            (fun k _ => mul_le_mul_of_nonneg_left (hle n k) (hnonneg i k))
            ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hj⟩
        _ ≤ 1 := by simpa only [mul_one] using hsub i

private theorem Mirror.pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (n : ℕ) :
    ∀ i j, 0 ≤ (Q ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> positivity
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hQ k j)

private theorem Mirror.norm_lt_one_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j < 1) :
    ‖A‖ < 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hr (i : ι) : (∑ j, ‖A i j‖₊ : NNReal) < 1 := by
    change ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) < (1 : ℝ)
    simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (hA i _)] using hrow i
  have hsup : (Finset.univ : Finset ι).sup (fun i => ∑ j, ‖A i j‖₊) < (1 : NNReal) :=
    (Finset.sup_lt_iff (show (⊥ : NNReal) < 1 from zero_lt_one)).mpr (fun i _ => hr i)
  exact_mod_cast hsup

private theorem Mirror.powers_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) [Nonempty ι] (M : ℕ) (hM : 0 < M) (hQ : ‖Q ^ M‖ < 1) :
    Tendsto (fun n : ℕ => Q ^ n) atTop (nhds 0) := by
  let C : ℝ := ∑ r ∈ Finset.range M, ‖Q ^ r‖
  have hlim : Tendsto (fun n : ℕ => ‖Q ^ M‖ ^ (n / M) * C) atTop (nhds 0) := by
    have hx := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := ‖Q ^ M‖) (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Q ^ M))] using hQ)
    simpa only [zero_mul, Function.comp_apply] using (hx.comp (Nat.tendsto_div_const_atTop hM.ne')).mul_const C
  apply squeeze_zero_norm (fun n => ?_) hlim
  have hr : n % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt n hM)
  have hC : ‖Q ^ (n % M)‖ ≤ C :=
    Finset.single_le_sum (fun r _ => norm_nonneg (Q ^ r)) hr
  calc
    ‖Q ^ n‖ = ‖(Q ^ M) ^ (n / M) * Q ^ (n % M)‖ := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ ‖(Q ^ M) ^ (n / M)‖ * ‖Q ^ (n % M)‖ := norm_mul_le _ _
    _ ≤ ‖Q ^ M‖ ^ (n / M) * C :=
      mul_le_mul (norm_pow_le _ _) hC (norm_nonneg _) (by positivity)

private theorem Mirror.series {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (M : ℕ) (hM : 0 < M) (hblock : ∀ i, Mirror.survival Q M i < 1) :
    let A := 1 - Q
    A.det ≠ 0 ∧ ∀ i : ι, HasSum (fun n => Mirror.survival Q n i)
      (A.cramer (fun _ => 1) i / A.det) := by
  let A := 1 - Q
  have hnorm := Mirror.norm_lt_one_of_rows (Q ^ M) (Mirror.pow_nonneg Q hQ M) hblock
  have hg := Mirror.powers_tendsto_zero Q M hM hnorm
  have hunit := IsUnit.one_sub_of_norm_lt_one hnorm
  have hdetprod := ((1 - Q ^ M).isUnit_iff_isUnit_det.mp hunit).ne_zero
  have hdet : A.det ≠ 0 := by
    intro hzero
    rw [← geom_sum_mul_neg Q M, Matrix.det_mul, show (1 - Q).det = 0 from hzero,
      mul_zero] at hdetprod
    exact hdetprod rfl
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunitA
  have hpartial (n : ℕ) : (∑ k ∈ Finset.range n, Q ^ k) = (1 - Q ^ n) * A⁻¹ := by
    rw [← geom_sum_mul_neg Q n, mul_assoc, hinv, mul_one]
  have hconv : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, Q ^ k)
      atTop (nhds A⁻¹) := by
    simp only [hpartial]
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))).sub hg).mul_const A⁻¹
  refine ⟨hdet, fun i => ?_⟩
  have hrowpos (n : ℕ) : 0 ≤ Mirror.survival Q n i :=
    Finset.sum_nonneg fun j _ => Mirror.pow_nonneg Q hQ n i j
  have hterm (j : ι) : Tendsto (fun n => (∑ k ∈ Finset.range n, Q ^ k) i j)
      atTop (nhds (A⁻¹ i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp hconv)
  have hsum := tendsto_finsetSum (s := Finset.univ) fun j _ => hterm j
  have hc := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A (fun _ => (1 : ℝ)) hunitA) i
  have hval : (∑ j, A⁻¹ i j) = A.cramer (fun _ => 1) i / A.det := by
    apply (eq_div_iff hdet).mpr
    rw [mul_comm]
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one] using hc
  rw [← hval, hasSum_iff_tendsto_nat_of_nonneg hrowpos]
  simp only [Matrix.sum_apply] at hsum
  simpa only [Mirror.survival, Finset.sum_comm (s := Finset.univ)] using hsum

private def Mirror.transition (N : ℕ) (q₁ q₂ p : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i j =>
    (if j.val + 1 = i.val + 1 - 1 then q₁ else 0) +
    (if j.val + 1 = i.val + 1 + 1 then q₂ else 0) +
    (if j.val + 1 = N - (i.val + 1) then p else 0)

private theorem Mirror.term_sum (N t : ℕ) (q : ℝ) :
    (∑ j : Fin (N - 1), if j.val + 1 = t then q else 0) =
      if 0 < t ∧ t < N then q else 0 := by
  by_cases h : 0 < t ∧ t < N
  · let j : Fin (N - 1) := ⟨t - 1, by omega⟩
    have ht : j.val + 1 = t := by dsimp [j]; omega
    rw [ite_eq_left h, Finset.sum_eq_single j, ite_eq_left ht]
    · intro k _ hne
      apply ite_eq_right
      intro hk
      exact hne (Fin.ext (by omega))
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    exact ite_eq_right (by omega)

private theorem Mirror.rows (N : ℕ) (q₁ q₂ p : ℝ) (i : Fin (N - 1)) :
    (∑ j, Mirror.transition N q₁ q₂ p i j) =
      (if 0 < i.val then q₁ else 0) + (if i.val + 2 < N then q₂ else 0) + p := by
  have hi := i.isLt
  unfold Mirror.transition
  simp only [Finset.sum_add_distrib, Mirror.term_sum]
  have hl : (0 < i.val + 1 - 1 ∧ i.val + 1 - 1 < N) ↔ 0 < i.val := by omega
  have hr : (0 < i.val + 1 + 1 ∧ i.val + 1 + 1 < N) ↔ i.val + 2 < N := by omega
  have hm : 0 < N - (i.val + 1) ∧ N - (i.val + 1) < N := by omega
  simp only [hl, hr, ite_eq_left hm]

private theorem Mirror.transition_nonneg (N : ℕ) (q₁ q₂ p : ℝ)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hp : 0 ≤ p) (i j : Fin (N - 1)) :
    0 ≤ Mirror.transition N q₁ q₂ p i j := by
  unfold Mirror.transition
  split <;> split <;> split <;> linarith

private theorem Mirror.rank_conditions (N : ℕ) (q₁ q₂ p : ℝ)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hp : 0 ≤ p) (hp1 : p < 1)
    (htotal : q₁ + q₂ + p = 1) :
    let Q := Mirror.transition N q₁ q₂ p
    (∀ i, ∑ j, Q i j ≤ 1) ∧
    ∃ rank : Fin (N - 1) → ℕ,
      (∀ i, 0 < rank i ∧ rank i ≤ N) ∧
      (∀ i, rank i = 1 → ∑ j, Q i j < 1) ∧
      (∀ i, 1 < rank i → ∃ j, rank j + 1 = rank i ∧ 0 < Q i j) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Mirror.rows]
    split <;> split <;> linarith
  · by_cases hleft : 0 < q₁
    · refine ⟨fun i => i.val + 1, fun i => by dsimp; have := i.isLt; omega, ?_, ?_⟩
      · intro i hi
        dsimp at hi
        rw [Mirror.rows, ite_eq_right (by omega : ¬ 0 < i.val)]
        split <;> linarith
      · intro i hi
        dsimp at hi ⊢
        let j : Fin (N - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
        refine ⟨j, by dsimp [j]; omega, ?_⟩
        have hj : j.val + 1 = i.val + 1 - 1 := by dsimp [j]; omega
        unfold Mirror.transition
        rw [ite_eq_left hj]
        split <;> split <;> linarith
    · have hright : 0 < q₂ := by linarith
      refine ⟨fun i => N - (i.val + 1), fun i => by dsimp; have := i.isLt; omega, ?_, ?_⟩
      · intro i hi
        dsimp at hi ⊢
        have := i.isLt
        rw [Mirror.rows, ite_eq_right (by omega : ¬ i.val + 2 < N)]
        split <;> linarith
      · intro i hi
        dsimp at hi ⊢
        have := i.isLt
        let j : Fin (N - 1) := ⟨i.val + 1, by omega⟩
        refine ⟨j, by dsimp [j]; omega, ?_⟩
        have hj : j.val + 1 = i.val + 1 + 1 := rfl
        unfold Mirror.transition
        rw [ite_eq_left hj]
        split <;> split <;> linarith

private def Mirror.system {ι : Type*} [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (if i = j then 1 else 0) - Q i j

theorem wishpool_solution : wishpool_target_prop := by
  intro N q₁ q₂ p hN h₁ h₂ hp hp1 htotal
  let : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  let Q := Mirror.transition N q₁ q₂ p
  have hnonneg := Mirror.transition_nonneg N q₁ q₂ p h₁ h₂ hp.le
  obtain ⟨hsub, rank, hrank, hboundary, hstep⟩ :=
    Mirror.rank_conditions N q₁ q₂ p h₁ h₂ hp.le hp1 htotal
  have hblock (i : Fin (N - 1)) : Mirror.survival Q N i < 1 :=
    Mirror.escape_in_block Q rank hnonneg hsub (fun j => (hrank j).1)
      hboundary hstep N i (hrank i).2
  obtain ⟨hdet, hs⟩ := Mirror.series Q hnonneg N (by omega) hblock
  have hA : Mirror.system Q = 1 - Q := by
    ext i j
    simp only [Mirror.system, Matrix.sub_apply, Matrix.one_apply]
  change (Mirror.system Q).det ≠ 0 ∧ ∀ i : Fin (N - 1),
    HasSum (fun n => Mirror.survival Q n i)
      ((Matrix.of (fun j k => if k = i then 1 else Mirror.system Q j k)).det /
        (Mirror.system Q).det)
  rw [hA]
  refine ⟨hdet, fun i => ?_⟩
  have hrep : (Matrix.of (fun j k : Fin (N - 1) => if k = i then 1 else (1 - Q) j k)) =
      (1 - Q).updateCol i (fun _ => 1) := by
    ext j k
    simp only [Matrix.of_apply, Matrix.updateCol_apply]
  rw [hrep]
  simpa only [Matrix.cramer_apply] using hs i
