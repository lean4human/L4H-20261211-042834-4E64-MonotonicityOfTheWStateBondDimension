import Mathlib

def wishpool_target_prop : Prop :=
  let hasRepresentation (n d : ℕ) : Prop :=
    ∃ A : Fin 2 → Matrix (Fin d) (Fin d) ℂ,
      ∀ w : Fin n → Fin 2,
        Matrix.trace (List.ofFn fun i => A (w i)).prod =
          if Finset.sum Finset.univ (fun i : Fin n => (w i).val) = 1
          then ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
          else 0
  ∀ n : ℕ, 0 < n →
    ∀ d : ℕ, 0 < d → hasRepresentation (n + 1) d →
      ∃ e : ℕ, 0 < e ∧ e ≤ d ∧ hasRepresentation n e
