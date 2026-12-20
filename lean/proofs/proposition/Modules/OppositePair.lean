import Permute
import DiagonalWeight

open Matrix

namespace SixW

lemma opposite_block_obstruction (X : C3) (y : Fin 3 → ℂ)
    (hy : y 1 = -y 0) (hyn : ∀ i, y i ≠ 0)
    (h04 : X 0 2=0) (h14 : X 1 2=0) (h40 : X 2 0=0) (h41 : X 2 1=0)
    (hdiag : X 2 2=0) (htrace : (X*diagonal y ^ 5).trace=0) :
    (X^5*diagonal y).trace=0 := by
  rw [diagonal_pow, trace_mul_diag, Fin.sum_univ_three] at htrace
  change X 0 0 * y 0 ^ 5 + X 1 1 * y 1 ^ 5 + X 2 2 * y 2 ^ 5=0 at htrace
  rw [hy,hdiag,zero_mul,add_zero] at htrace
  have he : (X 0 0-X 1 1)*y 0^5=0 := by linear_combination htrace
  have hx : X 0 0=X 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (hyn 0)))
  have hX : X = !![X 0 0,X 0 1,0;X 1 0,X 0 0,0;0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx,h04,h14,h40,h41,hdiag]
  have hp5 : (X^5) 0 0=(X^5) 1 1 ∧ (X^5) 2 2=0 := by
    rw [hX]
    constructor
    · simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_three]
      ring
    · simp [pow_succ,Matrix.mul_apply]
  rw [trace_mul_diag, Fin.sum_univ_three, hp5.1, hp5.2,hy]
  ring

end SixW
