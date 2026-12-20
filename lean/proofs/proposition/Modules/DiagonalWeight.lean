import Acyclic

open Matrix

namespace SixW

lemma trace_mul_diag (A : C3) (y : Fin 3 → ℂ) :
    (A * diagonal y).trace = ∑ i, A i i * y i := by simp [trace, diag]

lemma diag_mul_apply (v : Fin 3 → ℂ) (A : C3) (i j : Fin 3) :
    (diagonal v * A) i j = v i * A i j := by simp

lemma acyclic_weight_moment (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0)
    (hpair : ∀ i j, i ≠ j → X i j * X j i = 0)
    (htri : X 0 1 * X 1 2 * X 2 0 = 0)
    (htri' : X 0 2 * X 2 1 * X 1 0 = 0)
    (h0 : ((diagonal y)^6).trace = 0)
    (h1 : (X * (diagonal y)^5).trace = 0)
    (h2 : (X^2 * (diagonal y)^4).trace = 0) :
    (X^5 * diagonal y).trace = 0 := by
  let z := fun i => X i i / y i
  let Y₆ := diagonal (fun i => y i ^ 6)
  have hM (j k : ℕ) (hjk : j + k = 6) :
      (X^j * (diagonal y)^k).trace = ((diagonal z)^j * Y₆).trace := by
    simp only [Matrix.diagonal_pow, trace_mul_diag]
    apply Finset.sum_congr rfl
    intro i _
    rw [cycle_free_diag_pow X hpair htri htri' j i]
    dsimp [z, Y₆]
    rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    change _ = (X i i / y i)^j * (y i)^6
    rw [div_pow, ← hjk, pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy i))]
  have hm := trace_power_mul_eq_zero (diagonal z) Y₆
    (by decide : 0 < 3) le_rfl 5 (by
      intro j hj
      interval_cases j
      · simpa using (hM 0 6 rfl).symm.trans (by simpa using h0)
      · simpa using (hM 1 5 rfl).symm.trans (by simpa using h1)
      · exact (hM 2 4 rfl).symm.trans h2)
  simpa using (hM 5 1 rfl).trans hm

end SixW
