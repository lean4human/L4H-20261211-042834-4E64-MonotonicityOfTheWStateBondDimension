import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix

namespace SixW

def rationalPair (b : Fin 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  if b = 0 then !![1, 1, 1, -(13/4); 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] else
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def rationalTrace (w : Fin 6 → Fin 2) : ℚ :=
  (List.ofFn fun i => rationalPair (w i)).prod.trace

lemma rational_certificate : ∀ w : Fin 6 → Fin 2,
    rationalTrace w = if (∑ i, (w i).val) = 1 then 2 else 0 := by
  decide +kernel

noncomputable def normalization : ℂ := ((1 / Real.sqrt 6 : ℝ) : ℂ) / 2

noncomputable def complexPair (b : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (if b = 0 then 1 else normalization) • ((Rat.castHom ℂ).mapMatrix) (rationalPair b)

private lemma trace_map_rat (M : Matrix (Fin 4) (Fin 4) ℚ) :
    (((Rat.castHom ℂ).mapMatrix) M).trace = (M.trace : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Rat.cast_sum, RingHom.mapMatrix]

private lemma take_normalization (l : List (Fin 2)) :
    (l.map complexPair).prod =
      normalization ^ (l.count 1) •
        (Rat.castHom ℂ).mapMatrix (l.map rationalPair).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
      fin_cases b <;>
        simp only [List.map_cons, List.prod_cons, ih, complexPair, smul_mul_smul_comm]
      all_goals simp [Fin.isValue, pow_succ, mul_comm, RingHom.map_mul]

lemma complex_certificate (w : Fin 6 → Fin 2) :
    Matrix.trace (List.ofFn fun i => complexPair (w i)).prod =
      if (∑ i, (w i).val) = 1 then ((1/Real.sqrt 6 : ℝ) : ℂ) else 0 := by
  have hcount : ∀ w : Fin 6 → Fin 2,
      (List.ofFn w).count 1 = ∑ i, (w i).val := by decide +kernel
  change (List.ofFn (complexPair ∘ w)).prod.trace = _
  rw [← List.map_ofFn, take_normalization, Matrix.trace_smul, trace_map_rat]
  rw [List.map_ofFn, show ((List.ofFn (rationalPair ∘ w)).prod).trace = rationalTrace w by rfl, rational_certificate, hcount]
  split_ifs with hw
  · simp [normalization, hw]
  · simp

end SixW
