import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (q₁ q₂ p : ℝ),
    2 ≤ N → 0 ≤ q₁ → 0 ≤ q₂ → 0 < p → p < 1 → q₁ + q₂ + p = 1 →
    let state : Fin (N - 1) → ℕ := fun i => i.val + 1
    let Q : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := fun i j =>
      (if state j = state i - 1 then q₁ else 0) +
        (if state j = state i + 1 then q₂ else 0) +
        (if state j = N - state i then p else 0)
    let A : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := fun i j =>
      (if i = j then 1 else 0) - Q i j
    Matrix.det A ≠ 0 ∧
      ∀ i : Fin (N - 1),
        let replaced : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := fun j k =>
          if k = i then 1 else A j k
        HasSum (fun n : ℕ => Finset.sum Finset.univ (fun j : Fin (N - 1) => (Q ^ n) i j))
          (Matrix.det replaced / Matrix.det A)
