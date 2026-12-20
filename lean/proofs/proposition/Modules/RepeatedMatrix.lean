import Rescale
import ShiftedConditions
import DiagonalRelation

open Matrix

namespace SixW

def repeated (j r : ℂ) : C3 := !![1,j,0;0,1,0;0,0,r]

lemma repeated_pow (j r : ℂ) (n : ℕ) :
    repeated j r ^ n = !![1,(n:ℂ)*j,0;0,1,0;0,0,r^n] := by
  induction n with
  | zero => ext i k; fin_cases i <;> fin_cases k <;> simp [repeated]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [repeated, Matrix.mul_apply, Fin.sum_univ_three,
      Nat.cast_add, pow_succ, add_mul, add_comm]

lemma repeated_six (j r : ℂ) (h : ((repeated j r)^6).trace = 0) : r^6 = -2 := by
  rw [repeated_pow] at h
  simp [trace, diag, Fin.sum_univ_three] at h
  linear_combination h

private lemma repeated_inverse (j r : ℂ) (hn : r ≠ 0) :
    repeated j r * repeated (-j) r⁻¹ = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [repeated, Matrix.mul_apply, Fin.sum_univ_three, hn]

theorem repeated_relation (X : C3) (j r : ℂ) (hr : r ≠ 0)
    (h : Represents 3 ![X,repeated j r]) :
    ∃ _a b c d : ℂ, (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      (X 0 2 ≠ 0 ∨ X 1 2 ≠ 0 → b+c*r⁻¹+d*(r⁻¹)^2=0) ∧
      (X 2 0 ≠ 0 ∨ X 2 1 ≠ 0 → b+c*r+d*r^2=0) ∧
      (b+c+d ≠ 0 →
        X 1 0=0 ∧ X 1 1= X 0 0 ∧ X 0 1=j*X 0 0 ∧ X 2 2=r*X 0 0) := by
  obtain ⟨a,b,c,d,hne,he⟩ := invertible_relation _ h (repeated (-j) r⁻¹) (repeated_inverse j r hr)
  change a • (1:C3) + b • (X*repeated (-j) r⁻¹) +
    c • (repeated j r*X*repeated (-j) r⁻¹ ^ 2) +
    d • (repeated j r ^ 2*X*repeated (-j) r⁻¹ ^ 3)=0 at he
  have hex (i k : Fin 3) := congrArg (fun A : C3 => A i k) he
  have h02 := hex 0 2
  have h12 := hex 1 2
  have h20 := hex 2 0
  have h21 := hex 2 1
  have h00 := hex 0 0
  have h01 := hex 0 1
  have h10 := hex 1 0
  have h11 := hex 1 1
  have h22 := hex 2 2
  simp only [repeated_pow] at h02 h12 h20 h21 h00 h01 h10 h11 h22
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, repeated, Matrix.vecMul, dotProduct] at h02 h12 h20 h21 h00 h01 h10 h11 h22
  refine ⟨a,b,c,d,hne,?_,?_,?_⟩
  · intro hov
    by_contra hn
    have hzx : X 1 2=0 := by
      have hz : (b+c*r⁻¹+d*(r⁻¹)^2)*(r⁻¹*X 1 2)=0 := by linear_combination h12
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).resolve_left (inv_ne_zero hr)
    have hzy : X 0 2=0 := by
      rw [hzx] at h02
      have hz : (b+c*r⁻¹+d*(r⁻¹)^2)*(r⁻¹*X 0 2)=0 := by linear_combination h02
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).resolve_left (inv_ne_zero hr)
    exact hov.elim (fun h => h hzy) (fun h => h hzx)
  · intro hov
    by_contra hn
    have hz0 : X 2 0=0 := by
      have hz : (b+c*r+d*r^2)*X 2 0=0 := by linear_combination h20
      exact (mul_eq_zero.mp hz).resolve_left hn
    have hz1 : X 2 1=0 := by
      rw [hz0] at h21
      have hz : (b+c*r+d*r^2)*X 2 1=0 := by linear_combination h21
      exact (mul_eq_zero.mp hz).resolve_left hn
    exact hov.elim (fun h => h hz0) (fun h => h hz1)
  · intro hn
    have h10z : X 1 0=0 := by
      have hz : (b+c+d)*X 1 0=0 := by linear_combination h10
      exact (mul_eq_zero.mp hz).resolve_left hn
    rw [h10z] at h00 h11 h01
    simp only [mul_zero, zero_mul, add_zero] at h00 h11 h01
    have h11e : X 1 1=X 0 0 := by
      have hz : (b+c+d)*(X 1 1-X 0 0)=0 := by linear_combination h11-h00
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    rw [h11e] at h01
    have h01e : X 0 1=j*X 0 0 := by
      have hz : (b+c+d)*(X 0 1-j*X 0 0)=0 := by linear_combination h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    have h22e : X 2 2=r*X 0 0 := by
      have hr' : r*r⁻¹=1 := mul_inv_cancel₀ hr
      have hz : (b+c+d)*(X 2 2-r*X 0 0)=0 := by
        linear_combination r*h22-r*h00 -
          (b+c*(r*r⁻¹+1)+d*((r*r⁻¹)^2+r*r⁻¹+1))*X 2 2*hr'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    exact ⟨h10z,h11e,h01e,h22e⟩

end SixW
