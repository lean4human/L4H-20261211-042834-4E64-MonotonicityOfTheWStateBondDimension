import Shift

open Matrix

namespace SixW

structure ShiftedTraceConditions (X Y : C3) : Prop where
  six : (Y^6).trace = 0
  one : (X^5*Y).trace = SW
  x_y5 : (X*Y^5).trace = 0
  x2_y4 : (X^2*Y^4).trace = 0
  xy_xy_xy : ((X*Y)^3).trace = 0
  xy2_xy2 : ((X*Y^2)^2).trace = 0

lemma shift_traceConditions (X Y : C3) (h : Represents 3 ![X,Y]) (s : ℂ) :
    ShiftedTraceConditions (X - s • Y) Y := by
  have hs (w : Fin 6 → Fin 2) (hw : 0 < weight w) :=
    shift_preserves_nonzero_weight X Y s h w hw
  constructor
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![1,1,1,1,1,1] (by decide +kernel)
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![0,0,0,0,0,1] (by decide +kernel)
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![0,1,1,1,1,1] (by decide +kernel)
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![0,0,1,1,1,1] (by decide +kernel)
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![0,1,0,1,0,1] (by decide +kernel)
  · simpa [word,pairShift,List.ofFn_succ,List.ofFn_zero,pow_succ,mul_assoc,weight,Fin.sum_univ_succ]
      using hs ![0,1,1,0,1,1] (by decide +kernel)

end SixW
