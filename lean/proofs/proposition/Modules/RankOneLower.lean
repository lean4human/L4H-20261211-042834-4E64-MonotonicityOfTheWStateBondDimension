import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

open Matrix Polynomial

namespace SixW

variable {d : ℕ}

lemma trace_outer_pow (u v : Fin d → ℂ) (k : ℕ) :
    ((vecMulVec u v : Matrix (Fin d) (Fin d) ℂ) ^ (k+1)).trace =
      (v ⬝ᵥ u) ^ (k+1) := by
  have hmul : vecMulVec u v * vecMulVec u v = (v ⬝ᵥ u) • vecMulVec u v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hpow : ∀ r : ℕ, (vecMulVec u v : Matrix (Fin d) (Fin d) ℂ) ^ (r+1) =
      (v ⬝ᵥ u)^r • vecMulVec u v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ _ (r+1), ih, smul_mul_assoc, hmul, smul_smul, pow_succ]
  rw [hpow, trace_smul, trace_vecMulVec, smul_eq_mul, pow_succ, dotProduct_comm]

lemma trace_pow_mul_outer (X : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ)
    (j r : ℕ) :
    (((X^j) * vecMulVec u v) ^ (r+1)).trace =
      (((X^j) * vecMulVec u v).trace) ^ (r+1) := by
  rw [mul_vecMulVec, trace_outer_pow, trace_vecMulVec, dotProduct_comm]

lemma trace_power_mul_eq_zero (X Y : Matrix (Fin d) (Fin d) ℂ)
    (hd : 0 < d) (hd' : d ≤ 3) (k : ℕ)
    (h : ∀ j < 3, ((X^j) * Y).trace = 0) :
    ((X^k) * Y).trace = 0 := by
  have hmonic := X.charpoly_monic
  have hdeg : X.charpoly.natDegree = d := by simp
  have hne : X.charpoly ≠ 1 := by
    intro he
    simp [he] at hdeg
    omega
  have hdegree : (Polynomial.X ^ k %ₘ X.charpoly).natDegree < 3 :=
    (Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hmonic hne).trans_le
      (hdeg.symm ▸ hd')
  rw [X.pow_eq_aeval_mod_charpoly k, Polynomial.aeval_eq_sum_range' hdegree X]
  rw [Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j hj => by
    rw [smul_mul_assoc, Matrix.trace_smul, h j (Finset.mem_range.mp hj), smul_zero]

lemma rank_one_obstruction (X : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ)
    (hd : 0 < d) (hd' : d ≤ 3)
    (h0 : ((vecMulVec u v : Matrix (Fin d) (Fin d) ℂ)^6).trace = 0)
    (h1 : ((X * vecMulVec u v)^3).trace = 0)
    (h2 : ((X^2 * vecMulVec u v)^2).trace = 0) :
    (X^5 * vecMulVec u v).trace = 0 := by
  apply trace_power_mul_eq_zero X _ hd hd' 5
  intro j hj
  interval_cases j
  · have ht := trace_pow_mul_outer X u v 0 5
    rw [pow_zero, one_mul, h0] at ht
    simpa using (eq_zero_of_pow_eq_zero ht.symm : (vecMulVec u v).trace = 0)
  · have ht := trace_pow_mul_outer X u v 1 2
    rw [pow_one, h1] at ht
    simpa using (eq_zero_of_pow_eq_zero ht.symm : (X * vecMulVec u v).trace = 0)
  · have ht := trace_pow_mul_outer X u v 2 1
    rw [h2] at ht
    exact eq_zero_of_pow_eq_zero ht.symm

end SixW
