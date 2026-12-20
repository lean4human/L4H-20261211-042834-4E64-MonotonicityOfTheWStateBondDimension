import Upper
import RankOneLower

open Matrix

namespace SixW

def Represents (d : ℕ) (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ w : Fin 6 → Fin 2,
    Matrix.trace (List.ofFn fun i => A (w i)).prod =
      if (∑ i, (w i).val) = 1 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0

theorem upper : ∃ A : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ, Represents 4 A :=
  ⟨complexPair, complex_certificate⟩

theorem no_outer_representation {d : ℕ} (hd : 0 < d) (hd' : d ≤ 3)
    (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hA : Represents d A)
    (u v : Fin d → ℂ) (hY : A 1 = Matrix.vecMulVec u v) : False := by
  have h0 := hA ![1,1,1,1,1,1]
  have h1 := hA ![0,1,0,1,0,1]
  have h2 := hA ![0,0,1,0,0,1]
  have h5 := hA ![0,0,0,0,0,1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h0 h1 h2 h5
  have hz0 : ((A 1)^6).trace = 0 := by
    rw [show (A 1)^6 = A 1*(A 1*(A 1*(A 1*(A 1*A 1)))) by noncomm_ring]
    simpa using h0
  have hz1 : ((A 0 * A 1)^3).trace = 0 := by
    rw [show (A 0 * A 1)^3 = A 0*(A 1*(A 0*(A 1*(A 0*A 1)))) by noncomm_ring]
    simpa using h1
  have hz2 : ((A 0 ^ 2 * A 1)^2).trace = 0 := by
    rw [show (A 0 ^ 2 * A 1)^2 = A 0*(A 0*(A 1*(A 0*(A 0*A 1)))) by noncomm_ring]
    simpa using h2
  have hs : (A 0 ^ 5 * A 1).trace = ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
    rw [show A 0 ^ 5 * A 1 = A 0*(A 0*(A 0*(A 0*(A 0*A 1)))) by noncomm_ring]
    simpa using h5
  have hz : (A 0 ^ 5 * A 1).trace = 0 := by
    rw [hY] at hz0 hz1 hz2 ⊢
    exact rank_one_obstruction _ _ _ hd hd' hz0 hz1 hz2
  have hpos : 0 < (1 / Real.sqrt 6 : ℝ) := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp (hs.symm.trans hz))

end SixW
