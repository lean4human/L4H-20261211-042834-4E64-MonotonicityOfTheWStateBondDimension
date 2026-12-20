import RepeatedTriangular

namespace SixW

theorem repeated_obstruction (X : C3) (j r : ℂ)
    (h : Represents 3 ![X,repeated j r]) : False := by
  by_cases hu : lowerBlock X
  · exact repeated_triangular X j r h (.inr hu)
  by_cases hl : upperBlock X
  · exact repeated_triangular X j r h (.inl hl)
  simp only [lowerBlock, not_and_or] at hu
  simp only [upperBlock, not_and_or] at hl
  exact repeated_both_blocks X j r h hu hl

end SixW
