import Words

open Matrix

namespace SixW

noncomputable abbrev SW : ℂ := ((1 / Real.sqrt 6 : ℝ) : ℂ)

structure TraceConditions (X Y : C3) : Prop where
  zeroSix : (X^6).trace = 0
  six : (Y^6).trace = 0
  one : (X^5*Y).trace = SW
  x_y5 : (X*Y^5).trace = 0
  x2_y4 : (X^2*Y^4).trace = 0
  xy2_xy2 : ((X*Y^2)^2).trace = 0
  x2_y2_xy : (X^2*Y^2*X*Y).trace = 0
  x2y_x2y : ((X^2*Y)^2).trace = 0
  xy_xy_xy : ((X*Y)^3).trace = 0

lemma represents_traceConditions (A : Fin 2 → C3) (h : Represents 3 A) :
    TraceConditions (A 0) (A 1) := by
  have hword (w : Fin 6 → Fin 2) : (word A w).trace = if weight w = 1 then SW else 0 := h w
  constructor
  · convert hword ![0,0,0,0,0,0] using 1
    · congr 1
      simp only [word, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Fin.isValue,
        Matrix.cons_val_succ, Matrix.cons_val_zero, mul_one, pow_succ, mul_assoc]
      simp
    · rfl
  · convert hword ![1,1,1,1,1,1] using 1
    · congr 1
      simp only [word, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Fin.isValue,
        Matrix.cons_val_succ, Matrix.cons_val_zero, mul_one, pow_succ, mul_assoc]
      simp
    · rfl
  · convert hword ![0,0,0,0,0,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,1,1,1,1,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,0,1,1,1,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,1,1,0,1,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,0,1,1,0,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,0,1,0,0,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl
  · convert hword ![0,1,0,1,0,1] using 1
    · congr 1
      simp [word, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc]
    · rfl

end SixW
