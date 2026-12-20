import Partial

open Matrix

namespace SixW

abbrev C3 := Matrix (Fin 3) (Fin 3) ℂ

def jordan : C3 := !![0,1,0;0,0,1;0,0,0]

private lemma two_jordan (X : C3) :
    ((X * jordan^2)^2).trace = (X 2 0)^2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, jordan, pow_succ]

private lemma three_jordan (X : C3) (hz : X 2 0 = 0) :
    (X * X * jordan^2 * X * jordan).trace = X 1 0 * (X 2 1)^2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, jordan, pow_succ, hz]
  ring

private lemma repeated_jordan (X : C3) (hz : X 2 0 = 0) :
    ((X * jordan)^3).trace = (X 1 0)^3 + (X 2 1)^3 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, jordan, pow_succ, hz]

theorem nilpotent_jordan_obstruction (X : C3)
    (h1 : ((X * jordan^2)^2).trace = 0)
    (h2 : (X * X * jordan^2 * X * jordan).trace = 0)
    (h3 : ((X * jordan)^3).trace = 0) :
    (X^5 * jordan).trace = 0 := by
  have hz : X 2 0 = 0 := eq_zero_of_pow_eq_zero ((two_jordan X).symm.trans h1)
  have ha : X 1 0 = 0 := by
    have hm := (three_jordan X hz).symm.trans h2
    have hs := (repeated_jordan X hz).symm.trans h3
    rcases mul_eq_zero.mp hm with ha | hb
    · exact ha
    · rw [eq_zero_of_pow_eq_zero hb, zero_pow (by decide : (3:ℕ) ≠ 0), add_zero] at hs
      exact eq_zero_of_pow_eq_zero hs
  have hb : X 2 1 = 0 := by
    have hs := (repeated_jordan X hz).symm.trans h3
    rw [ha, zero_pow (by decide : (3:ℕ) ≠ 0), zero_add] at hs
    exact eq_zero_of_pow_eq_zero hs
  have ht : X.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | exact ha | exact hb | exact hz
  have ht' := ht.pow 5
  have ht10 : (X^5) 1 0 = 0 := ht' (by decide : (0:Fin 3) < 1)
  have ht21 : (X^5) 2 1 = 0 := ht' (by decide : (1:Fin 3) < 2)
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, jordan, ht10, ht21]

end SixW
