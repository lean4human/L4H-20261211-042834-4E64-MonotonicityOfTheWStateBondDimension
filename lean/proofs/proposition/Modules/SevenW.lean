import FullLower

open Matrix

namespace SixW

def sevenRaw (b : Fin 2) : Matrix (Fin 3) (Fin 3) ℚ :=
  if b=0 then !![0,1,0;1,0,1;0,0,0] else !![0,0,0;0,0,0;1,0,0]

def sevenTrace (w : Fin 7 → Fin 2) : ℚ :=
  (List.ofFn fun i => sevenRaw (w i)).prod.trace

lemma sevenRaw_certificate : ∀ w : Fin 7 → Fin 2,
    sevenTrace w = if weight w = 1 then 1 else 0 := by
  decide +kernel

noncomputable def sevenPair (b : Fin 2) : C3 :=
  (if b=0 then 1 else ((1/Real.sqrt 7:ℝ):ℂ)) •
    (Rat.castHom ℂ).mapMatrix (sevenRaw b)

private lemma seven_trace_map (X : Matrix (Fin 3) (Fin 3) ℚ) :
    ((Rat.castHom ℂ).mapMatrix X).trace = (X.trace : ℂ) := by
  simp [Matrix.trace,Matrix.diag,Rat.cast_sum,RingHom.mapMatrix]

private lemma seven_map (w : Fin 7 → Fin 2) :
    word (fun b => (Rat.castHom ℂ).mapMatrix (sevenRaw b)) w =
      (Rat.castHom ℂ).mapMatrix (List.ofFn fun i => sevenRaw (w i)).prod := by
  unfold word
  change (List.ofFn (((Rat.castHom ℂ).mapMatrix) ∘ (fun i => sevenRaw (w i)))).prod=_
  rw [← List.map_ofFn, map_list_prod]

private lemma seven_scalar_prod (s : ℂ) (w : Fin 7 → Fin 2) :
    (∏ i, if w i=0 then 1 else s) = s ^ weight w := by
  have heq : ∀ i : Fin 7, (if w i=0 then 1 else s) = s^(w i).val := by
    intro i
    generalize w i = b
    fin_cases b <;> simp
  rw [Finset.prod_congr rfl (fun i _ => heq i),Finset.prod_pow_eq_pow_sum]
  rfl

theorem seven_certificate (w : Fin 7 → Fin 2) :
    (word sevenPair w).trace = if weight w = 1 then ((1/Real.sqrt 7:ℝ):ℂ) else 0 := by
  unfold sevenPair
  rw [word_scale,Matrix.trace_smul,seven_map,seven_trace_map]
  change (∏ i, if w i=0 then 1 else ((1/Real.sqrt 7:ℝ):ℂ)) •
    (sevenTrace w : ℂ) = _
  rw [seven_scalar_prod,sevenRaw_certificate]
  split_ifs with h
  · simp [h]
  · simp

end SixW
