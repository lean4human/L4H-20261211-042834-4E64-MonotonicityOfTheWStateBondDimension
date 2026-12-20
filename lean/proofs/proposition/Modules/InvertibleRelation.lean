import Words

open Matrix

namespace SixW

lemma word_hi_poly (A : Fin 2 → C3) (g : Fin 4 → ℂ) :
    ∑ i, g i • word A (highWord i) =
    g 0 • (A 1 ^ 3) + g 1 • (A 0 * A 1 ^ 2) +
      g 2 • (A 1 * A 0 * A 1) + g 3 • (A 1 ^ 2 * A 0) := by
  simp [Fin.sum_univ_succ, word, highWord, List.ofFn_succ, List.ofFn_zero, pow_succ, mul_assoc,
    add_assoc]

theorem invertible_relation (A : Fin 2 → C3) (h : Represents 3 A) (B : C3)
    (hB : A 1 * B = 1) :
    ∃ a b c d : ℂ, (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      a • (1 : C3) + b • (A 0 * B) + c • (A 1 * A 0 * B^2) +
        d • (A 1^2 * A 0 * B^3) = 0 := by
  obtain ⟨g,hg,hgn⟩ := Fintype.not_linearIndependent_iff.mp (highWords_dependent A h)
  rw [word_hi_poly] at hg
  have h1 : A 1 ^ 3 * B ^ 3 = 1 := by
    calc
      _ = A 1 ^ 2 * (A 1 * B) * B ^ 2 := by noncomm_ring
      _ = A 1 ^ 2 * B ^ 2 := by rw [hB, mul_one]
      _ = A 1 * (A 1 * B) * B := by noncomm_ring
      _ = 1 := by rw [hB, mul_one, hB]
  have h2 : A 0 * A 1^2 * B^3 = A 0 * B := by
    calc
      _ = A 0 * A 1 * (A 1 * B) * B^2 := by noncomm_ring
      _ = A 0 * A 1 * B^2 := by rw [hB,mul_one]
      _ = A 0 * (A 1 * B) * B := by noncomm_ring
      _ = _ := by rw [hB,mul_one]
  have h3 : A 1 * A 0 * A 1 * B^3 = A 1 * A 0 * B^2 := by
    calc
      _ = A 1 * A 0 * (A 1 * B) * B^2 := by noncomm_ring
      _ = _ := by rw [hB,mul_one]
  have hr := congrArg (fun M : C3 => M * B^3) hg
  simp only [add_mul, smul_mul_assoc, h1, h2, h3, zero_mul] at hr
  refine ⟨g 0,g 1,g 2,g 3,?_ ,hr⟩
  by_contra hs
  push Not at hs
  obtain ⟨hb,hc,hd⟩ := hs
  have ha : g 0 = 0 := by
    simp only [hb,hc,hd,zero_smul,add_zero] at hr
    have he := congrArg (fun M : C3 => M 0 0) hr
    simpa using he
  obtain ⟨i,hi⟩ := hgn
  fin_cases i <;> first | exact hi ha | exact hi hb | exact hi hc | exact hi hd

end SixW
