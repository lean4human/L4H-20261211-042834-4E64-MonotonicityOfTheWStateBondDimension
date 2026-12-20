import DiagonalRelation

namespace SixW

lemma ratio_ne_one (y : Fin 3 → ℂ) (hy : ∀ i, y i ≠ 0)
    (_hi : Function.Injective y) {i j : Fin 3} (hij : i ≠ j) :
    y i/y j ≠ 1 := by
  intro he
  exact hij (_hi ((div_eq_one_iff_eq (hy j)).mp he))

lemma ratio_triple (y : Fin 3 → ℂ) (hy : ∀ i, y i ≠ 0)
    (i j k : Fin 3) : (y i/y j)*(y j/y k)*(y k/y i)=1 := by
  field_simp
  exact div_self (mul_ne_zero (mul_ne_zero (hy i) (hy j)) (hy k))

lemma ratio_degenerate_six (a b c : ℂ)
    (r : ℂ) (hr : r^3=1) (hab : a/b=r) (hbc : b/c=r)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : a^6+b^6+c^6=0) : False := by
  have h₁ : a=r*b := (div_eq_iff hb).mp hab
  have h₂ : b=r*c := (div_eq_iff hc).mp hbc
  have h₃ : r^6=1 := by rw [show (6:ℕ)=3+3 by decide, pow_add, hr, mul_one]
  have h₄ : b^6=c^6 := by rw [h₂,mul_pow,h₃,one_mul]
  have h₅ : a^6=c^6 := by rw [h₁,mul_pow,h₃,one_mul,h₄]
  rw [h₄,h₅] at hs
  have hcc : (3:ℂ)*c^6=0 := by linear_combination hs
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hcc

lemma triangle_ratio_only_one (y : Fin 3 → ℂ) (hy : ∀ i, y i ≠ 0)
    (_hi : Function.Injective y)
    (hs : y 0 ^ 6 + y 1 ^ 6 + y 2 ^ 6 = 0)
    (r : ℂ) (hu : y 0/y 1=r) (hv : y 1/y 2=r) (hw : y 2/y 0=r) : False := by
  have hh := ratio_triple y hy 0 1 2
  rw [hu,hv,hw] at hh
  have hr : r^3=1 := by linear_combination hh
  exact ratio_degenerate_six _ _ _ r hr hu hv (hy 1) (hy 2) hs

lemma triangle_two_reciprocal (a b c r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hs : a^6+b^6+c^6=0)
    (hu : a/b=r ∨ a/b=r⁻¹) (hv : b/c=r ∨ b/c=r⁻¹) (hw : c/a=r ∨ c/a=r⁻¹) : False := by
  have hprod : (a/b)*(b/c)*(c/a)=1 := by field_simp
  have hri : r⁻¹ ≠ 1 := by simpa using hr1
  have hri0 : r⁻¹ ≠ 0 := inv_ne_zero hr0
  rcases hu with xu | xu <;> rcases hv with xv | xv <;> rcases hw with xw | xw <;>
    rw [xu,xv,xw] at hprod
  · exact ratio_degenerate_six a b c r (by linear_combination hprod) xu xv hb hc hs
  · apply hr1
    field_simp [hr0] at hprod
    exact hprod
  · apply hr1
    rwa [mul_inv_cancel₀ hr0, one_mul] at hprod
  · apply hri
    rwa [mul_inv_cancel₀ hr0, one_mul] at hprod
  · apply hr1
    rwa [inv_mul_cancel₀ hr0, one_mul] at hprod
  · apply hri
    rwa [inv_mul_cancel₀ hr0, one_mul] at hprod
  · apply hri
    rwa [mul_assoc, inv_mul_cancel₀ hr0, mul_one] at hprod
  · exact ratio_degenerate_six a b c r⁻¹ (by linear_combination hprod) xu xv hb hc hs

end SixW
