import RepeatedMatrix
import Ratios

open Matrix

namespace SixW

lemma bipartite_odd_trace (X : C3) (j r : ℂ)
    (h00 : X 0 0=0) (h01 : X 0 1=0) (h10 : X 1 0=0) (h11 : X 1 1=0)
    (h22 : X 2 2=0) :
    (X^5 * repeated j r).trace=0 := by
  have hx : X=!![0,0,X 0 2;0,0,X 1 2;X 2 0,X 2 1,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h00,h01,h10,h11,h22]
  rw [hx]
  simp [repeated, trace, diag, Fin.sum_univ_three, Matrix.mul_apply,pow_succ]

lemma repeated_both_blocks (X : C3) (j r : ℂ) (h : Represents 3 ![X,repeated j r])
    (hu : X 0 2 ≠ 0 ∨ X 1 2 ≠ 0) (hl : X 2 0 ≠ 0 ∨ X 2 1 ≠ 0) :
    False := by
  have hc := represents_traceConditions _ h
  change TraceConditions X (repeated j r) at hc
  have hsix := repeated_six j r hc.six
  have hr : r≠0 := by rintro rfl; norm_num at hsix
  have h1 : r≠1 := by rintro rfl; norm_num at hsix
  have h2 : r⁻¹≠1 := by simpa using h1
  have h3 : r≠r⁻¹ := by
    intro he
    have hh := congrArg (fun x : ℂ => x*r) he
    change r*r=r⁻¹*r at hh
    rw [inv_mul_cancel₀ hr, ← pow_two] at hh
    have hp : r^6=1 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,hh,one_pow]
    rw [hp] at hsix
    norm_num at hsix
  obtain ⟨a,b,c,d,hne,hr1,hr2,hdiag⟩ := repeated_relation X j r hr h
  have hq : b+c+d≠0 := by
    intro hzero
    exact quad_no_three b c d 1 r r⁻¹ hne h1.symm h2.symm h3
      (by simpa using hzero) (hr2 hl) (hr1 hu)
  obtain ⟨h10,h11,h01,h22⟩ := hdiag hq
  let W := X - X 0 0 • repeated j r
  have hf := shift_traceConditions X (repeated j r) h (X 0 0)
  have hz := bipartite_odd_trace W j r
    (by simp [W,repeated]) (by simp [W,repeated,h01,mul_comm])
    (by simp [W,repeated,h10]) (by simp [W,repeated,h11])
    (by simp [W,repeated,h22,mul_comm])
  exact Complex.ofReal_ne_zero.mpr (by positivity : (1/Real.sqrt 6:ℝ)≠0) (hf.one.symm.trans hz)

end SixW
