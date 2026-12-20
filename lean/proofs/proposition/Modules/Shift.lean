import TraceConditions

open Matrix

namespace SixW

def pairShift (X Y : C3) (s : ℂ) (b : Fin 2) : C3 :=
  if b=0 then X - s • Y else Y

def shiftCoeff (s : ℂ) (a b : Fin 2) : ℂ :=
  if a=0 then (if b=0 then 1 else -s) else (if b=0 then 0 else 1)

lemma pairShift_eq (X Y : C3) (s : ℂ) (a : Fin 2) :
    pairShift X Y s a = ∑ b : Fin 2, shiftCoeff s a b • (![X,Y] : Fin 2 → C3) b := by
  fin_cases a <;> simp [pairShift, shiftCoeff, Fin.sum_univ_two, sub_eq_add_neg]

lemma shift_word_eq (X Y : C3) (s : ℂ) {n : ℕ} (w : Fin n → Fin 2) :
    word (pairShift X Y s) w =
      ∑ v : Fin n → Fin 2, (∏ i, shiftCoeff s (w i) (v i)) • word ![X,Y] v := by
  induction n with
  | zero =>
    simp [word]
  | succ n ih =>
    let e : Fin 2 × (Fin n → Fin 2) ≃ (Fin (n+1) → Fin 2) := Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)
    rw [← Fintype.sum_equiv e (fun p : Fin 2 × (Fin n → Fin 2) =>
      (∏ i, shiftCoeff s (w i) (e p i)) • word ![X,Y] (e p))
      (fun v => (∏ i, shiftCoeff s (w i) (v i)) • word ![X,Y] v)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    unfold word
    simp_rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    change pairShift X Y s (w 0) * word (pairShift X Y s) (fun i => w i.succ) = _
    rw [pairShift_eq, ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, smul_mul_smul_comm]
    rfl

lemma weight_mono_of_coeff_ne (s : ℂ) {n : ℕ} (w v : Fin n → Fin 2)
    (hn : ∏ i, shiftCoeff s (w i) (v i) ≠ 0) :
    ∀ i, (w i).val ≤ (v i).val := by
  intro i
  have hne := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
  revert hne
  generalize w i = a
  generalize v i = b
  fin_cases a <;> fin_cases b <;> norm_num [shiftCoeff]

lemma shift_preserves_nonzero_weight (X Y : C3) (s : ℂ)
    (h : Represents 3 ![X,Y]) (w : Fin 6 → Fin 2) (hw : 0 < weight w) :
    (word (pairShift X Y s) w).trace = if weight w = 1 then SW else 0 := by
  rw [shift_word_eq, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, show ∀ v : Fin 6 → Fin 2, (word ![X,Y] v).trace = if weight v = 1 then SW else 0 from h]
  by_cases hW : weight w = 1
  · rw [ite_eq_left hW, Finset.sum_eq_single w]
    · have hc : ∀ i, shiftCoeff s (w i) (w i) = 1 := by
        intro i
        generalize w i = a
        fin_cases a <;> norm_num [shiftCoeff]
      simp [hc, hW]
    · intro v _ hne
      by_cases hv : weight v = 1
      · rw [ite_eq_left hv]
        have hc : ∏ i, shiftCoeff s (w i) (v i) = 0 := by
          by_contra hh
          have hm := weight_mono_of_coeff_ne s w v hh
          have hsum : ∑ i, (w i).val = ∑ i, (v i).val := hW.trans hv.symm
          have he := (Finset.sum_eq_sum_iff_of_le (fun i _ => hm i)).mp hsum
          apply hne
          funext i
          exact Fin.ext ((he i (Finset.mem_univ i)).symm)
        simp [hc]
      · simp [hv]
    · simp
  · rw [ite_eq_right hW]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : weight v = 1
    · rw [ite_eq_left hv]
      have hc : ∏ i, shiftCoeff s (w i) (v i) = 0 := by
        by_contra hh
        have hm := weight_mono_of_coeff_ne s w v hh
        have hle : weight w ≤ weight v := Finset.sum_le_sum fun i _ => hm i
        omega
      simp [hc]
    · simp [hv]

end SixW
