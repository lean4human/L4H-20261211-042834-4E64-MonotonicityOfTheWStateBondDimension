import RepeatedBipartite

open Matrix

namespace SixW

abbrev C2 := Matrix (Fin 2) (Fin 2) ℂ

def topBlock (A : C3) : C2 := A.submatrix (Fin.castAdd 1) (Fin.castAdd 1)

def upperBlock (A : C3) : Prop := A 2 0=0 ∧ A 2 1=0

def lowerBlock (A : C3) : Prop := A 0 2=0 ∧ A 1 2=0

lemma upperBlock_mul {A B : C3} (ha : upperBlock A) (hb : upperBlock B) :
    upperBlock (A*B) := by
  rcases ha with ⟨ha0,ha1⟩
  rcases hb with ⟨hb0,hb1⟩
  constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_three,ha0,ha1,hb0,hb1]

lemma lowerBlock_mul {A B : C3} (ha : lowerBlock A) (hb : lowerBlock B) :
    lowerBlock (A*B) := by
  rcases ha with ⟨ha0,ha1⟩
  rcases hb with ⟨hb0,hb1⟩
  constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_three,ha0,ha1,hb0,hb1]

lemma topBlock_mul_upper {A B : C3} (hb : upperBlock B) :
    topBlock (A*B)=topBlock A*topBlock B := by
  ext i j
  rcases hb with ⟨hb0,hb1⟩
  fin_cases i <;> fin_cases j <;>
    simp [topBlock,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,hb0,hb1]

lemma topBlock_mul_lower {A B : C3} (ha : lowerBlock A) :
    topBlock (A*B)=topBlock A*topBlock B := by
  ext i j
  rcases ha with ⟨ha0,ha1⟩
  fin_cases i <;> fin_cases j <;>
    simp [topBlock,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,ha0,ha1]

lemma upperBlock_pow {A : C3} (ha : upperBlock A) (n : ℕ) : upperBlock (A^n) := by
  induction n with
  | zero => simp [upperBlock]
  | succ n ih => rw [pow_succ]; exact upperBlock_mul ih ha

lemma lowerBlock_pow {A : C3} (ha : lowerBlock A) (n : ℕ) : lowerBlock (A^n) := by
  induction n with
  | zero => simp [lowerBlock]
  | succ n ih => rw [pow_succ]; exact lowerBlock_mul ih ha

lemma topBlock_pow_upper {A : C3} (ha : upperBlock A) (n : ℕ) :
    topBlock (A^n)=(topBlock A)^n := by
  induction n with
  | zero => simp [topBlock]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih => rw [pow_succ,topBlock_mul_upper ha,ih,pow_succ]

lemma topBlock_pow_lower {A : C3} (ha : lowerBlock A) (n : ℕ) :
    topBlock (A^n)=(topBlock A)^n := by
  induction n with
  | zero => simp [topBlock]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih => rw [pow_succ,topBlock_mul_lower (lowerBlock_pow ha n),ih,pow_succ]

lemma corner_mul_upper {A B : C3} (ha : upperBlock A) :
    (A*B) 2 2=A 2 2*B 2 2 := by
  rcases ha with ⟨h0,h1⟩
  simp [Matrix.mul_apply,Fin.sum_univ_three,h0,h1]

lemma corner_mul_lower {A B : C3} (hb : lowerBlock B) :
    (A*B) 2 2=A 2 2*B 2 2 := by
  rcases hb with ⟨h0,h1⟩
  simp [Matrix.mul_apply,Fin.sum_univ_three,h0,h1]

lemma corner_pow_upper {A : C3} (ha : upperBlock A) (n : ℕ) :
    (A^n) 2 2=(A 2 2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,corner_mul_upper (upperBlock_pow ha n),ih,pow_succ]

lemma corner_pow_lower {A : C3} (ha : lowerBlock A) (n : ℕ) :
    (A^n) 2 2=(A 2 2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,corner_mul_lower ha,ih,pow_succ]

lemma trace_top_corner (A : C3) : A.trace = (topBlock A).trace + A 2 2 := by
  simp [trace,diag,topBlock,Fin.sum_univ_three,Fin.sum_univ_two]

lemma topBlock_repeated (j r : ℂ) : topBlock (repeated j r)=!![1,j;0,1] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

lemma repeated_upper (j r : ℂ) : upperBlock (repeated j r) := by
  constructor <;> rfl

lemma repeated_lower (j r : ℂ) : lowerBlock (repeated j r) := by
  constructor <;> rfl

lemma twoPower (j : ℂ) (n : ℕ) :
    (!![1,j;0,1] : C2)^n = !![1,(n:ℂ)*j;0,1] := by
  induction n with
  | zero => ext i k; fin_cases i <;> fin_cases k <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Nat.cast_add,add_mul,add_comm]

lemma two_block_zero (B : C2) (j : ℂ)
    (h1 : (B*(!![1,j;0,1]:C2)^5).trace=0)
    (h2 : (B^2*(!![1,j;0,1]:C2)^4).trace=0)
    (h3 : ((B*(!![1,j;0,1]:C2)^2)^2).trace=0) :
    B^2=0 := by
  rw [twoPower] at h1 h2 h3
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,pow_succ] at h1 h2 h3
  let t := B 0 0+B 1 1
  let f := j*B 1 0
  let δ := B.det
  have ht : t+5*f=0 := by
    dsimp [t,f]
    linear_combination h1
  have hδ₂ : t^2-2*δ+4*t*f=0 := by
    dsimp [t,f,δ]
    rw [Matrix.det_fin_two]
    linear_combination h2
  have hδ₃ : (t+2*f)^2-2*δ=0 := by
    dsimp [t,f,δ]
    rw [Matrix.det_fin_two]
    linear_combination h3
  have hz : f^2=0 := by
    linear_combination (hδ₃-hδ₂)/4
  have hf : f=0 := eq_zero_of_pow_eq_zero hz
  have ht0 : t=0 := by simpa [hf] using ht
  have hd : δ=0 := by
    rw [hf,ht0] at hδ₂
    linear_combination -hδ₂/2
  have htr : B.trace=0 := by simpa [trace,diag,Fin.sum_univ_two,t] using ht0
  have hdet : B.det=0 := hd
  have hh := B.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two,htr,hdet] at hh
  simpa using hh

theorem repeated_triangular (X : C3) (j r : ℂ) (h : Represents 3 ![X,repeated j r])
    (htri : upperBlock X ∨ lowerBlock X) : False := by
  have hc := represents_traceConditions _ h
  change TraceConditions X (repeated j r) at hc
  have hs := repeated_six j r hc.six
  have hr : r ≠ 0 := by rintro rfl; norm_num at hs
  let s := X 2 2 / r
  let W := X - s • repeated j r
  have hz : W 2 2=0 := by simp [W,s,repeated,div_mul_cancel₀ _ hr]
  have hf := shift_traceConditions X (repeated j r) h s
  let B := topBlock W
  let Y := repeated j r
  let J : C2 := !![1,j;0,1]
  have hJ : topBlock Y=J := topBlock_repeated j r
  have hw : upperBlock W ∨ lowerBlock W := by
    rcases htri with hu | hl
    · left
      rcases hu with ⟨h0,h1⟩
      constructor <;> simp [W,repeated,h0,h1]
    · right
      rcases hl with ⟨h0,h1⟩
      constructor <;> simp [W,repeated,h0,h1]
  have hp (n m : ℕ) (hn : n≠0) :
      topBlock (W^n*Y^m)=B^n*J^m ∧ (W^n*Y^m) 2 2=0 := by
    rcases hw with hu | hl
    · constructor
      · rw [topBlock_mul_upper (upperBlock_pow (repeated_upper j r) m),topBlock_pow_upper hu,topBlock_pow_upper (repeated_upper j r),hJ]
      · rw [corner_mul_upper (upperBlock_pow hu n),corner_pow_upper hu,hz,zero_pow hn,zero_mul]
    · constructor
      · rw [topBlock_mul_lower (lowerBlock_pow hl n),topBlock_pow_lower hl,topBlock_pow_lower (repeated_lower j r),hJ]
      · rw [corner_mul_lower (lowerBlock_pow (repeated_lower j r) m),corner_pow_lower hl,hz,zero_pow hn,zero_mul]
  have h1 : (B*J^5).trace=0 := by
    have he := hp 1 5 (by decide)
    have hm := hf.x_y5
    change (W*Y^5).trace=0 at hm
    rw [← pow_one W,trace_top_corner,he.1,he.2,add_zero,pow_one] at hm
    exact hm
  have h2 : (B^2*J^4).trace=0 := by
    have he := hp 2 4 (by decide)
    have hm := hf.x2_y4
    rw [trace_top_corner,he.1,he.2,add_zero] at hm
    exact hm
  have h3 : ((B*J^2)^2).trace=0 := by
    have he := hp 1 2 (by decide)
    rw [pow_one,pow_one] at he
    have hm := hf.xy2_xy2
    rw [trace_top_corner] at hm
    rcases hw with hu | hl
    · have hwu := upperBlock_mul hu (upperBlock_pow (repeated_upper j r) 2)
      rw [topBlock_pow_upper hwu,corner_pow_upper hwu,he.1,he.2,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hm
      exact hm
    · have hwl := lowerBlock_mul hl (lowerBlock_pow (repeated_lower j r) 2)
      rw [topBlock_pow_lower hwl,corner_pow_lower hwl,he.1,he.2,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hm
      exact hm
  have hb := two_block_zero B j h1 h2 h3
  have hb5 : B^5=0 := by rw [show (5:ℕ)=2+3 by decide,pow_add,hb,zero_mul]
  have he := hp 5 1 (by decide)
  have hm := hf.one
  change (W^5*Y).trace=SW at hm
  rw [← pow_one Y,trace_top_corner,he.1,he.2,add_zero,hb5,zero_mul,trace_zero] at hm
  exact Complex.ofReal_ne_zero.mpr (by positivity : (1/Real.sqrt 6:ℝ)≠0) hm.symm

end SixW
