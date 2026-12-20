import RepeatedBasis

open Matrix Module LinearMap Polynomial

namespace SixW

def repeatedRaw (a j b : ℂ) : C3 := !![a,j,0;0,a,0;0,0,b]

lemma repeatedRaw_pow (a j b : ℂ) (n : ℕ) :
    repeatedRaw a j b ^ (n+1) = !![a^(n+1),((n+1:ℕ):ℂ)*a^n*j,0;0,a^(n+1),0;0,0,b^(n+1)] := by
  induction n with
  | zero => simp [repeatedRaw]
  | succ n ih =>
    rw [pow_succ _ (n+1),ih]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [repeatedRaw,Matrix.mul_apply,Fin.sum_univ_three,pow_succ,Nat.cast_add]
    ring

lemma repeatedRaw_trace_six (a j b : ℂ) : (repeatedRaw a j b ^ 6).trace = 2*a^6+b^6 := by
  rw [show (6:ℕ)=5+1 by decide,repeatedRaw_pow]
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  ring

lemma normalizeRepeated (X : C3) (a j b : ℂ) (h : Represents 3 ![X,repeatedRaw a j b])
    (ha : a≠0) : False := by
  obtain ⟨X',h'⟩ := normalizeSecond X (repeatedRaw a j b) a ha h
  have he : a⁻¹ • repeatedRaw a j b = repeated (a⁻¹*j) (a⁻¹*b) := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [repeatedRaw,repeated,ha]
  rw [he] at h'
  exact repeated_obstruction _ _ _ h'

lemma repeatedRaw_noRep (X : C3) (a j b : ℂ) (h : Represents 3 ![X,repeatedRaw a j b])
    (hab : a≠b) : False := by
  have hf := represents_traceConditions _ h
  change TraceConditions X (repeatedRaw a j b) at hf
  have hs : 2*a^6+b^6=0 := (repeatedRaw_trace_six a j b).symm.trans hf.six
  have ha : a≠0 := by
    intro he
    rw [he,zero_pow (by decide : (6:ℕ)≠0),mul_zero,zero_add] at hs
    exact hab (he.trans (eq_zero_of_pow_eq_zero hs).symm)
  exact normalizeRepeated X a j b h ha

end SixW
