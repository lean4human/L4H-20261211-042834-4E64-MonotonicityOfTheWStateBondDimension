import Target
import SevenW

open SixW

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h7 : ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ,
      ∀ w : Fin 7 → Fin 2,
        Matrix.trace (List.ofFn fun i => A (w i)).prod =
          if Finset.sum Finset.univ (fun i : Fin 7 => (w i).val) = 1
          then ((1 / Real.sqrt (7 : ℝ) : ℝ) : ℂ)
          else 0 := ⟨sevenPair,seven_certificate⟩
  obtain ⟨d,hd,hd3,A,hA⟩ := h 6 (by norm_num) 3 (by norm_num) h7
  have h4 : 4 ≤ d := SixW.lower d hd A hA
  omega
