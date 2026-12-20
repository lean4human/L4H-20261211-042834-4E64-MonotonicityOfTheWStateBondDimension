import RepeatedLower
import DistinctDiagonal
import SingularDiagonal

open Matrix

namespace SixW

def cMat (P : C3ˣ) (A : C3) : C3 := (↑P : C3) * A * (↑P⁻¹ : C3)

lemma cMat_mul (P : C3ˣ) (A B : C3) : cMat P (A*B) = cMat P A*cMat P B := by
  unfold cMat
  simp [Matrix.mul_assoc]

lemma cMat_one (P : C3ˣ) : cMat P 1=1 := by simp [cMat]

lemma cMat_word (P : C3ˣ) (A : Fin 2 → C3) {n : ℕ} (w : Fin n → Fin 2) :
    word (fun a => cMat P (A a)) w = cMat P (word A w) := by
  induction n with
  | zero => simp [word, cMat_one]
  | succ n ih =>
    simp only [word, List.ofFn_succ, List.prod_cons]
    change cMat P (A (w 0)) * word (fun a => cMat P (A a)) (fun i => w i.succ) =
      cMat P (A (w 0) * word A (fun i => w i.succ))
    rw [ih, cMat_mul]

theorem represents_conjugate (P : C3ˣ) (A : Fin 2 → C3)
    (h : Represents 3 A) : Represents 3 (fun a => cMat P (A a)) := by
  intro w
  change (word (fun a => cMat P (A a)) w).trace = _
  rw [cMat_word]
  unfold cMat
  rw [Matrix.trace_units_conj]
  exact h w

lemma represents_pair_eq (A : Fin 2 → C3) (h : Represents 3 A) :
    Represents 3 ![A 0,A 1] := by
  have he : (![A 0,A 1] : Fin 2 → C3)=A := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

lemma jordan_form_not_represents (X : C3) (h : Represents 3 ![X,jordan]) : False := by
  have hh := represents_traceConditions _ h
  change TraceConditions X jordan at hh
  have hz := nilpotent_jordan_obstruction X hh.xy2_xy2
    (by simpa [pow_two] using hh.x2_y2_xy) hh.xy_xy_xy
  exact Complex.ofReal_ne_zero.mpr (by positivity : (1/Real.sqrt 6:ℝ)≠0) (hh.one.symm.trans hz)

lemma singular_diagonal_not_represents (X : C3) (r : ℂ)
    (h : Represents 3 ![X,singularDiagonal r]) : False := by
  have hh := represents_traceConditions _ h
  change TraceConditions X (singularDiagonal r) at hh
  have hr : r^6 = -1 := by
    have hs := hh.six
    simp [singularDiagonal,Matrix.diagonal_pow,trace,diag,Fin.sum_univ_three] at hs
    linear_combination hs
  have hz := singular_diagonal_obstruction X r hr hh.x_y5 hh.xy2_xy2
    hh.x2_y4 hh.x2_y2_xy hh.x2y_x2y
  exact Complex.ofReal_ne_zero.mpr (by positivity : (1/Real.sqrt 6:ℝ)≠0) (hh.one.symm.trans hz)

end SixW
