import TripleRoot

open Matrix Module LinearMap Polynomial

namespace SixW

lemma diag_three_noRep (X : C3) (y : Fin 3 → ℂ) (hi : Function.Injective y)
    (h : Represents 3 ![X,diagonal y]) : False := by
  by_cases hn : ∀ i, y i≠0
  · exact distinct_diagonal_obstruction X y hn hi h
  push Not at hn
  obtain ⟨i,hi0⟩ := hn
  have hn' : ∀ k, k≠i → y k≠0 := by
    intro k hk he
    exact hk (hi (he.trans hi0.symm))
  have hp : ∃ j k : Fin 3, j≠k ∧ j≠i ∧ k≠i := by
    fin_cases i
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨j,k,hjk,hji,hki⟩ := hp
  let e := Equiv.ofBijective (permutation (permForPair j k)) (permutation_bijective _)
  have hE0 : e 0=j := permForPair_first j k hjk
  have hE1 : e 1=k := permForPair_second j k hjk
  have hE2 : e 2=i := by
    have h2j : e 2≠j := by rw [← hE0]; exact e.injective.ne (by decide)
    have h2k : e 2≠k := by rw [← hE1]; exact e.injective.ne (by decide)
    revert h2j h2k hjk hji hki
    generalize e 2 = l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  let Z := permMat e X
  let v := fun p => y (e p)
  have he : permMat e (diagonal y)=diagonal v := by
    ext p q
    by_cases hpq : p=q
    · subst q
      simp [permMat,v]
    · simp [permMat,v,Matrix.diagonal_apply_ne,e.injective.ne hpq,hpq]
  have hrep' : Represents 3 ![Z,diagonal v] := by
    have hh := represents_perm e ![X,diagonal y] h
    convert hh using 1
    funext b
    fin_cases b <;> simp [Z,he]
  have ha : v 0≠0 := by simp [v,hE0,hn' j hji]
  obtain ⟨Z',hz⟩ := normalizeSecond Z (diagonal v) (v 0) ha hrep'
  have hyform : (v 0)⁻¹ • diagonal v=singularDiagonal (v 1/v 0) := by
    ext p q
    by_cases hh : p=q
    · subst q
      fin_cases p <;> simp [singularDiagonal,v,hE2,hi0,div_eq_mul_inv,mul_comm,hE0,hn' j hji]
    · simp [singularDiagonal,Matrix.diagonal_apply_ne,hh]
  rw [hyform] at hz
  exact singular_diagonal_not_represents _ _ hz

lemma distinctRoots_noRep (A : Fin 2 → C3) (h : Represents 3 A)
    (a b c : ℂ) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hr : (toEnd (A 1)).charpoly.roots={a,b,c}) : False := by
  let y : Fin 3 → ℂ := ![a,b,c]
  have hi : Function.Injective y := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [y]
  have hy : ∀ i, (toEnd (A 1)).HasEigenvalue (y i) := by
    intro i
    apply hasEigenvalue_of_roots
    rw [hr]
    fin_cases i <;> simp [y]
  obtain ⟨v,hv⟩ := distinctEigenbasis _ y hi hy
  have hrep := changeBasis_represents A h v
  have hrep' := represents_pair_eq _ hrep
  rw [hv] at hrep'
  exact diag_three_noRep _ _ hi hrep'

end SixW
