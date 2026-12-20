import InvertibleRelation
import DiagonalWeight

open Matrix

namespace SixW

theorem diagonal_relation (X : C3) (y : Fin 3 → ℂ) (hy : ∀ i, y i ≠ 0)
    (h : Represents 3 ![X, diagonal y]) :
    ∃ a b c d : ℂ, (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      (∀ i j, i ≠ j → X i j ≠ 0 → b+c*(y i/y j)+d*(y i/y j)^2 = 0) ∧
      (∀ i, a + (b+c+d)*(X i i/y i) = 0) := by
  let B := diagonal fun i => (y i)⁻¹
  have hB : (![X,diagonal y] : Fin 2 → C3) 1 * B = 1 := by
    simp [B, diagonal_mul_diagonal, hy, ← diagonal_one]
  obtain ⟨a,b,c,d,hne,he⟩ := invertible_relation _ h B hB
  refine ⟨a,b,c,d,hne,?_ ,?_⟩
  · intro i j hij hx
    have hentry := congrArg (fun M : C3 => M i j) he
    simp [B, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, diagonal_pow,
      Matrix.one_apply_ne hij, Pi.pow_apply] at hentry
    have hz : (b+c*(y i/y j)+d*(y i/y j)^2) * (X i j / y j) = 0 := by
      simp only [div_eq_mul_inv, ← inv_pow] at hentry ⊢
      linear_combination hentry
    exact (mul_eq_zero.mp hz).resolve_right (div_ne_zero hx (hy j))
  · intro i
    have hentry := congrArg (fun M : C3 => M i i) he
    simp [B, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, diagonal_pow,
      Pi.pow_apply] at hentry
    have hcancel : y i * (y i)⁻¹ = 1 := mul_inv_cancel₀ (hy i)
    rw [div_eq_mul_inv]
    linear_combination hentry - c * X i i * (y i)⁻¹ * hcancel -
      d * X i i * (y i)⁻¹ * (y i * (y i)⁻¹ + 1) * hcancel

lemma quad_no_three (b c d x y z : ℂ) (hne : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : b+c*x+d*x^2=0) (hy : b+c*y+d*y^2=0) (hz : b+c*z+d*z^2=0) : False := by
  have hl (s t : ℂ) (hst : s ≠ t)
      (hs : b+c*s+d*s^2=0) (ht : b+c*t+d*t^2=0) : c+d*(s+t)=0 := by
    have hh : (s-t)*(c+d*(s+t))=0 := by linear_combination hs-ht
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hst)
  have h1 := hl x y hxy hx hy
  have h2 := hl x z hxz hx hz
  have hd : d=0 := by
    have hh : d*(y-z)=0 := by linear_combination h1-h2
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hyz)
  have hc : c=0 := by simpa [hd] using h1
  have hb : b=0 := by simpa [hc,hd] using hx
  simp [hb,hc,hd] at hne

end SixW
