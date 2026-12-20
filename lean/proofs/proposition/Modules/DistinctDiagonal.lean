import OneRatio
import ZeroDiagLower

open Matrix

namespace SixW

theorem distinct_diagonal_obstruction (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0) (hi : Function.Injective y)
    (h : Represents 3 ![X, diagonal y]) : False := by
  obtain ⟨a,b,c,d,hne,hroots,hdiag⟩ := diagonal_relation X y hy h
  by_cases hprop : ∃ s : ℂ, ∀ i, X i i = s * y i
  · obtain ⟨s,hs⟩ := hprop
    have hf := shift_traceConditions X (diagonal y) h s
    have hzero : ∀ i, (X-s • diagonal y) i i=0 := by
      intro i
      simp [hs]
    have hz := zero_diag_obstruction _ y hy hzero hf.xy_xy_xy
    exact Complex.ofReal_ne_zero.mpr (by positivity : (1 / Real.sqrt 6 : ℝ) ≠ 0) (hf.one.symm.trans hz)
  · have h1 : b+c+d=0 := by
      by_contra hnon
      apply hprop
      refine ⟨-a/(b+c+d),fun i => ?_⟩
      have hz := hdiag i
      symm
      apply (eq_div_iff (hy i)).mp
      apply (div_eq_iff hnon).2
      linear_combination -hz
    by_cases hnon : ∃ i j : Fin 3, i≠j ∧ X i j≠0
    · obtain ⟨i,j,hij,hij'⟩ := hnon
      let r := y i / y j
      have hr := hroots i j hij hij'
      apply single_ratio_obstruction X y hy hi r _ h
      intro p q hpq hx
      by_contra hneq
      have hr' := hroots p q hpq hx
      exact quad_no_three b c d 1 r (y p/y q) hne
        (Ne.symm (ratio_ne_one y hy hi hij))
        (Ne.symm (ratio_ne_one y hy hi hpq)) (Ne.symm hneq)
        (by simpa using h1) hr hr'
    · push Not at hnon
      exact single_ratio_obstruction X y hy hi 0
        (fun i j hij hx => (hx (hnon i j hij)).elim) h

end SixW
