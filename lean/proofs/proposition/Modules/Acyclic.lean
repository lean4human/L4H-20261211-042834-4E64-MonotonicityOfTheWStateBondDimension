import JordanLower

open Matrix

namespace SixW

def permutation (k : Fin 6) : Fin 3 → Fin 3 :=
  (![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] :
    Fin 6 → Fin 3 → Fin 3) k

lemma permutation_bijective : ∀ k : Fin 6, Function.Bijective (permutation k) := by
  decide +kernel

lemma acyclic_order : ∀ g : Fin 3 → Fin 3 → Bool,
    (∀ i j, i ≠ j → (g i j = true → g j i = false)) →
    (g 0 1 = true → g 1 2 = true → g 2 0 = false) →
    (g 0 2 = true → g 2 1 = true → g 1 0 = false) →
    ∃ k : Fin 6, ∀ i j, j < i → g (permutation k i) (permutation k j) = false := by
  decide +kernel

theorem cycle_free_diag_pow (X : C3)
    (hpair : ∀ i j : Fin 3, i ≠ j → X i j * X j i = 0)
    (htri : X 0 1 * X 1 2 * X 2 0 = 0)
    (htri' : X 0 2 * X 2 1 * X 1 0 = 0) (n : ℕ) (i : Fin 3) :
    (X^n) i i = (X i i)^n := by
  classical
  let g : Fin 3 → Fin 3 → Bool := fun i j => decide (X i j ≠ 0)
  obtain ⟨k,hk⟩ := acyclic_order g
    (by
      intro a b hn hab
      have ha : X a b ≠ 0 := of_decide_eq_true hab
      have hb : X b a = 0 := (mul_eq_zero.mp (hpair a b hn)).resolve_left ha
      simp [g, hb])
    (by
      intro hab hbc
      have ha : X 0 1 ≠ 0 := of_decide_eq_true hab
      have hb : X 1 2 ≠ 0 := of_decide_eq_true hbc
      have hc : X 2 0 = 0 := (mul_eq_zero.mp htri).resolve_left (mul_ne_zero ha hb)
      simp [g, hc])
    (by
      intro hab hbc
      have ha : X 0 2 ≠ 0 := of_decide_eq_true hab
      have hb : X 2 1 ≠ 0 := of_decide_eq_true hbc
      have hc : X 1 0 = 0 := (mul_eq_zero.mp htri').resolve_left (mul_ne_zero ha hb)
      simp [g, hc])
  let e := Equiv.ofBijective (permutation k) (permutation_bijective k)
  let Z := X.submatrix e e
  have hZ : Z.IsUpperTriangular := by
    intro a b h
    have hfalse := hk a b h
    simpa [g, Z, e] using hfalse
  have hpow : ∀ n a, (Z^n) a a = (Z a a)^n := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n hn =>
      intro a
      rw [pow_succ, pow_succ]
      change ∑ b : Fin 3, (Z^n) a b * Z b a = (Z a a)^n * Z a a
      rw [Finset.sum_eq_single a]
      · rw [hn]
      · intro b _ hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [hZ.pow n hlt, zero_mul]
        · rw [hZ hgt, mul_zero]
      · simp
  have hreindex : X^n = (Z^n).submatrix e.symm e.symm := by
    let F := Matrix.reindexAlgEquiv ℂ ℂ e.symm
    have hF : F X = Z := rfl
    have hFn : F (X^n) = Z^n := by rw [map_pow, hF]
    have he := congrArg F.symm hFn
    have hsymm : F.symm (Z^n) = (Z^n).submatrix e.symm e.symm := by
      dsimp [F]
    rw [hsymm] at he
    simpa only [AlgEquiv.symm_apply_apply] using he
  rw [hreindex]
  change (Z^n) (e.symm i) (e.symm i) = _
  rw [hpow]
  simp [Z]

end SixW
