import Ratios
import OppositePair

open Matrix

namespace SixW

lemma single_ratio_no_triangle (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0)
    (hi : Function.Injective y)
    (hs : y 0 ^ 6+y 1 ^ 6+y 2 ^ 6=0)
    (r : ℂ)
    (h : ∀ i j : Fin 3, i ≠ j → X i j ≠ 0 → y i/y j=r) :
    X 0 1*X 1 2*X 2 0=0 ∧ X 0 2*X 2 1*X 1 0=0 := by
  constructor
  · by_contra hn
    exact triangle_ratio_only_one y hy hi hs r
      (h 0 1 (by decide) (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
      (h 1 2 (by decide) (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
      (h 2 0 (by decide) (right_ne_zero_of_mul hn))
  · by_contra hn
    have h₀ := h 0 2 (by decide) (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h₁ := h 2 1 (by decide) (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h₂ := h 1 0 (by decide) (right_ne_zero_of_mul hn)
    have hprod := ratio_triple y hy 0 2 1
    rw [h₀,h₁,h₂] at hprod
    have hr : r^3=1 := by linear_combination hprod
    exact ratio_degenerate_six (y 0) (y 2) (y 1) r hr h₀ h₁ (hy 2) (hy 1)
      (by linear_combination hs)

lemma single_ratio_two_cycle (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0) (hi : Function.Injective y)
    (r : ℂ) (h : ∀ i j : Fin 3, i ≠ j → X i j ≠ 0 → y i/y j=r)
    (i j : Fin 3) (hij : i ≠ j) (hpair : X i j*X j i ≠ 0) :
    y j = -y i ∧ r = -1 := by
  have h₀ := h i j hij (left_ne_zero_of_mul hpair)
  have h₁ := h j i hij.symm (right_ne_zero_of_mul hpair)
  have h2 : (y i/y j)*(y j/y i)=1 := by field_simp; exact div_self (mul_ne_zero (hy i) (hy j))
  rw [h₀,h₁] at h2
  have hmul : (r-1)*(r+1)=0 := by linear_combination h2
  have hne : r ≠ 1 := h₀ ▸ ratio_ne_one y hy hi hij
  have he : r = -1 := by
    have := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    linear_combination this
  have hEq := (div_eq_iff (hy i)).mp h₁
  rw [he, neg_one_mul] at hEq
  exact ⟨hEq,he⟩

def permForPair : Fin 3 → Fin 3 → Fin 6 := fun i j =>
  if i=0 then if j=1 then 0 else 1
  else if i=1 then if j=0 then 2 else 3
  else if j=0 then 4 else 5

lemma permForPair_first : ∀ i j, i≠j → permutation (permForPair i j) 0=i := by decide +kernel
lemma permForPair_second : ∀ i j, i≠j → permutation (permForPair i j) 1=j := by decide +kernel

theorem single_ratio_obstruction (X : C3) (y : Fin 3 → ℂ)
    (hy : ∀ i, y i ≠ 0) (hi : Function.Injective y)
    (r : ℂ) (h : ∀ i j : Fin 3, i ≠ j → X i j ≠ 0 → y i/y j=r)
    (hrep : Represents 3 ![X, diagonal y]) : False := by
  have hc := represents_traceConditions _ hrep
  change TraceConditions X (diagonal y) at hc
  have hs : y 0 ^ 6+y 1 ^ 6+y 2 ^ 6=0 := by
    simpa [diagonal_pow,Matrix.trace,Matrix.diag,Fin.sum_univ_three] using hc.six
  have htri := single_ratio_no_triangle X y hy hi hs r h
  by_cases hpair : ∀ i j : Fin 3, i≠j → X i j*X j i=0
  · have hz := acyclic_weight_moment X y hy hpair htri.1 htri.2 hc.six hc.x_y5 hc.x2_y4
    exact Complex.ofReal_ne_zero.mpr (by positivity : (1 / Real.sqrt 6 : ℝ) ≠ 0) (hc.one.symm.trans hz)
  · push Not at hpair
    obtain ⟨i,j,hij,hpair⟩ := hpair
    obtain ⟨hopp,hr⟩ := single_ratio_two_cycle X y hy hi r h i j hij hpair
    let k := permForPair i j
    let e := Equiv.ofBijective (permutation k) (permutation_bijective k)
    let Z := permMat e X
    let v := fun i => y (e i)
    have hE0 : e 0=i := permForPair_first i j hij
    have hE1 : e 1=j := permForPair_second i j hij
    have hv : v 1 = -v 0 := by simp [v,hE0,hE1,hopp]
    have hvn : ∀ i, v i ≠ 0 := fun i => hy _
    have hvi : Function.Injective v := hi.comp e.injective
    have he : permMat e (diagonal y) = diagonal v := by
      ext p q
      by_cases hpq : p=q
      · subst q
        simp [permMat,v]
      · simp [permMat,v,Matrix.diagonal_apply_ne,Equiv.injective e |>.ne hpq,hpq]
    have hrep' : Represents 3 ![Z,diagonal v] := by
      have hh := represents_perm e ![X,diagonal y] hrep
      convert hh using 1
      funext b
      fin_cases b <;> simp [Z,he]
    have hratio : ∀ p q : Fin 3, p ≠ q → Z p q ≠ 0 → v p/v q=-1 := by
      intro p q hpq hz
      rw [← hr]
      exact h (e p) (e q) (e.injective.ne hpq) hz
    have hz (p q : Fin 3) (hpq : p≠q) (hne : v p ≠ -v q) : Z p q=0 := by
      by_contra hh
      apply hne
      simpa using (div_eq_iff (hvn q)).mp (hratio p q hpq hh)
    have h02 : Z 0 2=0 := hz 0 2 (by decide) (by
      intro ht
      have heq : v 1=v 2 := by rw [hv,ht,neg_neg]
      exact (by decide : (1:Fin 3)≠2) (hvi heq))
    have h20 : Z 2 0=0 := hz 2 0 (by decide) (by
      intro ht
      exact (by decide : (2:Fin 3)≠1) (hvi (ht.trans hv.symm)))
    have h12 : Z 1 2=0 := hz 1 2 (by decide) (by
      intro ht
      rw [hv,neg_inj] at ht
      exact (by decide : (0:Fin 3)≠2) (hvi ht))
    have h21 : Z 2 1=0 := hz 2 1 (by decide) (by
      intro ht
      rw [hv,neg_neg] at ht
      exact (by decide : (2:Fin 3)≠0) (hvi ht))
    let s := Z 2 2 / v 2
    let W := Z - s • diagonal v
    have h00' : W 2 2=0 := by
      simp [W,s,div_mul_cancel₀ _ (hvn 2)]
    have off (p q : Fin 3) (hpq : p≠q) : W p q=Z p q := by simp [W,Matrix.diagonal_apply_ne _ hpq]
    have hf := shift_traceConditions Z (diagonal v) hrep' s
    have hout := opposite_block_obstruction W v hv hvn
      ((off 0 2 (by decide)).trans h02) ((off 1 2 (by decide)).trans h12)
      ((off 2 0 (by decide)).trans h20) ((off 2 1 (by decide)).trans h21)
      h00' hf.x_y5
    exact Complex.ofReal_ne_zero.mpr (by positivity : (1 / Real.sqrt 6 : ℝ) ≠ 0) (hf.one.symm.trans hout)

end SixW
