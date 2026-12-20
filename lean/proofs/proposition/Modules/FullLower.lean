import DistinctBasis

open Matrix Module LinearMap Polynomial

namespace SixW

lemma repeatedRoots_noRep (A : Fin 2 → C3) (h : Represents 3 A)
    (a b : ℂ) (hab : a≠b)
    (hr : (toEnd (A 1)).charpoly.roots={a,a,b}) : False := by
  obtain ⟨v,j,hv⟩ := repeated_basis _ a b hab hr
  have hrep := changeBasis_represents A h v
  have hrep' := represents_pair_eq _ hrep
  rw [hv] at hrep'
  exact repeatedRaw_noRep _ a j b hrep' hab

theorem no_three_representation (A : Fin 2 → C3) (h : Represents 3 A) : False := by
  obtain ⟨a,b,c,hr⟩ := roots_three (toEnd (A 1))
  by_cases hab : a=b
  · subst b
    by_cases hac : a=c
    · subst c
      exact tripleRoot_noRep A h a hr
    · exact repeatedRoots_noRep A h a c hac hr
  by_cases hac : a=c
  · subst c
    apply repeatedRoots_noRep A h a b hab
    rw [hr]
    change a ::ₘ b ::ₘ {a} = a ::ₘ a ::ₘ {b}
    congr 1
    exact Multiset.cons_swap b a 0
  by_cases hbc : b=c
  · subst c
    apply repeatedRoots_noRep A h b a (Ne.symm hab)
    rw [hr]
    change a ::ₘ b ::ₘ {b} = b ::ₘ b ::ₘ {a}
    rw [Multiset.cons_swap a b]
    congr 1
    exact Multiset.cons_swap a b 0
  exact distinctRoots_noRep A h a b c hab hac hbc hr

theorem lower (d : ℕ) (_hd : 0<d) (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (h : Represents d A) : 4 ≤ d := by
  by_contra! hl
  obtain ⟨B,hB⟩ := pad_representation (by omega : d≤3) A h
  exact no_three_representation B hB

end SixW
