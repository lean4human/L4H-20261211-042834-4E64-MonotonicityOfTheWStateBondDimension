import Acyclic

open Matrix

namespace SixW

def singularDiagonal (r : ℂ) : C3 := Matrix.diagonal ![1,r,0]

private lemma tr_xy5 (X : C3) (r : ℂ) :
    (X * singularDiagonal r ^ 5).trace = X 0 0 + r^5 * X 1 1 := by
  simp [singularDiagonal, Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_diagonal]
  ring

private lemma tr_xy22 (X : C3) (r : ℂ) :
    ((X * singularDiagonal r ^ 2)^2).trace =
      (X 0 0)^2 + r^4 * (X 1 1)^2 + 2*r^2*(X 0 1 * X 1 0) := by
  simp [singularDiagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_apply, pow_succ]
  ring

private lemma tr_x2y4 (X : C3) (r : ℂ) :
    (X^2 * singularDiagonal r ^ 4).trace =
      (X 0 0)^2 + X 0 1 * X 1 0 + X 0 2 * X 2 0 +
      r^4*((X 1 1)^2 + X 0 1 * X 1 0 + X 1 2 * X 2 1) := by
  simp [singularDiagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_apply, pow_succ]
  ring

private lemma tr_x2y2xy (X : C3) (r : ℂ) :
    (X^2 * singularDiagonal r ^ 2 * X * singularDiagonal r).trace =
      (X^2) 0 0 * X 0 0 + r^3 * (X^2) 1 1 * X 1 1 +
      r^2 * (X^2) 0 1 * X 1 0 + r * (X^2) 1 0 * X 0 1 := by
  simp [singularDiagonal, Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_apply]
  ring

private lemma tr_xy_sq (M : C3) (r : ℂ) :
    ((M * singularDiagonal r)^2).trace =
      (M 0 0)^2 + r^2*(M 1 1)^2 + 2*r*(M 0 1 * M 1 0) := by
  simp [singularDiagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_apply, pow_succ]
  ring

theorem singular_diagonal_obstruction (X : C3) (r : ℂ) (hr : r^6 = -1)
    (h1 : (X * singularDiagonal r ^ 5).trace = 0)
    (h2 : ((X * singularDiagonal r ^ 2)^2).trace = 0)
    (h3 : (X^2 * singularDiagonal r ^ 4).trace = 0)
    (h4 : (X^2 * singularDiagonal r ^ 2 * X * singularDiagonal r).trace = 0)
    (h5 : ((X^2 * singularDiagonal r)^2).trace = 0) :
    (X^5 * singularDiagonal r).trace = 0 := by
  have hne : r ≠ 0 := by
    intro h
    norm_num [h] at hr
  have hdiag : X 1 1 = r * X 0 0 := by
    rw [tr_xy5] at h1
    linear_combination X 1 1 * hr - r * h1
  have hpair : X 0 1 * X 1 0 = 0 := by
    rw [tr_xy22, hdiag] at h2
    have hzero : (2*r^2) * (X 0 1 * X 1 0) = 0 := by
      linear_combination h2 - (X 0 0)^2 * hr
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hne))
  let R := X 0 2 * X 2 0
  let S := X 1 2 * X 2 1
  let U := X 0 2 * X 2 1 * X 1 0
  let V := X 1 2 * X 2 0 * X 0 1
  have hRS : R + r^4*S = 0 := by
    rw [tr_x2y4, hdiag, hpair] at h3
    dsimp [R, S]
    linear_combination h3 - (X 0 0)^2 * hr
  have hX200 : (X^2) 0 0 = (X 0 0)^2 + R := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hpair, R]
  have hX211 : (X^2) 1 1 = r^2 * (X 0 0)^2 + S := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hdiag, S]
    linear_combination hpair
  have hX201 : (X^2) 0 1 = (X 0 0 + X 1 1) * X 0 1 + X 0 2 * X 2 1 := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hX210 : (X^2) 1 0 = (X 0 0 + X 1 1) * X 1 0 + X 1 2 * X 2 0 := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hcycle : r^2*U + r*V = 0 := by
    rw [tr_x2y2xy, hX200, hX211, hX201, hX210, hdiag] at h4
    dsimp [U, V]
    linear_combination h4 - (X 0 0)^3*hr - X 0 0*hRS -
      ((r^2+r)*(X 0 0+r*X 0 0))*hpair
  have hUV : U * V = 0 := by
    dsimp [U, V]
    linear_combination (X 0 2 * X 2 1 * X 1 2 * X 2 0)*hpair
  have hU : U = 0 := by
    rcases mul_eq_zero.mp hUV with hU | hV
    · exact hU
    · rw [hV, mul_zero, add_zero] at hcycle
      exact (mul_eq_zero.mp hcycle).resolve_left (pow_ne_zero _ hne)
  have hV : V = 0 := by
    rw [hU, mul_zero, zero_add] at hcycle
    exact (mul_eq_zero.mp hcycle).resolve_left hne
  have hp2 : (X^2) 0 1 * (X^2) 1 0 = R*S := by
    rw [hX201, hX210]
    dsimp [R, S] at *
    dsimp [U, V] at hU hV
    linear_combination (X 0 0+X 1 1)^2*hpair + (X 0 0+X 1 1)*(hU+hV)
  have hD : (X^2) 0 0 = -r^4 * (X^2) 1 1 := by
    rw [hX200, hX211]
    linear_combination hRS + (X 0 0)^2*hr
  rw [tr_xy_sq, hp2, hD] at h5
  have hzero : (-2*r^5)*S^2 = 0 := by
    linear_combination h5 - (r^2 * ((X^2) 1 1)^2)*hr - 2*r*S*hRS
  have hS : S = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hne)))
  have hR : R = 0 := by simpa [hS] using hRS
  have hpow := cycle_free_diag_pow X
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | contradiction
        | exact hpair
        | exact hR
        | exact hS
        | rw [mul_comm]; first | exact hpair | exact hR | exact hS)
    (by dsimp [V] at hV; linear_combination hV)
    (by dsimp [U] at hU; linear_combination hU) 5
  simp [singularDiagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_diagonal, hpow, hdiag]
  linear_combination (X 0 0)^5*hr

end SixW
