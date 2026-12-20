import DiagonalWeight
import TraceConditions

open Matrix

namespace SixW

private lemma trace_cube_zero_diag (X : C3) (h : ∀ i, X i i = 0) :
    (X^3).trace = 3*X.det := by
  simp [trace, diag, Fin.sum_univ_three, Matrix.mul_apply, pow_succ, Matrix.det_fin_three, h]
  ring

lemma zeroDiag_cube (X : C3) (h : ∀ i, X i i = 0) (hd : X.det=0) :
    X^3 = (X 0 1*X 1 0+X 0 2*X 2 0+X 1 2*X 2 1) • X := by
  rw [Matrix.det_fin_three] at hd
  simp only [h, zero_mul, mul_zero, sub_zero, zero_add] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, pow_succ, Fin.sum_univ_three, h, Matrix.smul_apply] <;>
    first | solve | linear_combination hd | ring

lemma zero_diag_obstruction (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0) (h : ∀ i, X i i = 0)
    (h3 : ((X*diagonal y)^3).trace=0) :
    (X^5 * diagonal y).trace = 0 := by
  have hXY : ∀ i, (X*diagonal y) i i = 0 := by simp [h]
  have hd : X.det = 0 := by
    rw [trace_cube_zero_diag _ hXY, Matrix.det_mul, Matrix.det_diagonal] at h3
    have hprod : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
    have hz : (3:ℂ)*X.det = 0 := (mul_eq_zero.mp (by simpa [mul_assoc] using h3 : (3*X.det)*(∏ i,y i)=0)).resolve_right hprod
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  set u := X 0 1*X 1 0+X 0 2*X 2 0+X 1 2*X 2 1
  have hc : X^3 = u • X := zeroDiag_cube X h hd
  have he : X^5 = u^2 • X := by
    calc
      _ = X^3*X^2 := by rw [← pow_add]
      _ = u • (X^3) := by rw [hc, smul_mul_assoc]; congr 1; rw [← pow_succ']; exact hc
      _ = _ := by rw [hc,smul_smul,pow_two]
  rw [he,smul_mul_assoc,Matrix.trace_smul,trace_mul_diag]
  simp [h]

end SixW
