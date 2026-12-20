import Words
import Mathlib.Analysis.Complex.Polynomial.Basic

open Matrix

namespace SixW

lemma word_scale (A : Fin 2 → C3) (s : Fin 2 → ℂ)
    {n : ℕ} (w : Fin n → Fin 2) :
    word (fun b => s b • A b) w = (∏ i, s (w i)) • word A w := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    change (s (w 0) • A (w 0))*word (fun b => s b • A b) (fun i => w i.succ) = _
    rw [ih, smul_mul_smul_comm]
    rfl

lemma word_scale_product (s : Fin 2 → ℂ) :
    ∀ w : Fin 6 → Fin 2, ∏ i, s (w i) = (s 0)^(6-weight w)*(s 1)^(weight w) := by
  intro w
  obtain ⟨x₀,x₁,h⟩ : ∃ x₀ x₁ : ℂ, s = ![x₀,x₁] := ⟨s 0,s 1,by
    funext i
    fin_cases i <;> rfl⟩
  rw [h]
  simp only [weight]
  have hg : (∏ i : Fin 6, (![x₀,x₁] : Fin 2 → ℂ) (w i)) =
       x₀ ^ (6-∑ i, (w i).val)*x₁ ^ (∑ i, (w i).val) := by
    -- The two exponents count the letters.
    have hco : ∀ i : Fin 6, (![x₀,x₁] : Fin 2 → ℂ) (w i) =
        x₀^(1-(w i).val)*x₁^((w i).val) := by
      intro i
      generalize w i = b
      fin_cases b <;> simp
    rw [show (∏ i, (![x₀,x₁] : Fin 2 → ℂ) (w i)) =
      ∏ i : Fin 6, x₀^(1-(w i).val)*x₁^((w i).val) from Finset.prod_congr rfl (fun i _ => hco i)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr
    have he : ∀ w : Fin 6 → Fin 2, (∑ i : Fin 6, (1 - (w i).val)) = 6-(∑ i : Fin 6, (w i).val) := by
      decide +kernel
    exact he w
  exact hg

lemma represents_rescale (A : Fin 2 → C3) (s t : ℂ) (hscale : s^5*t=1)
    (h : Represents 3 A) :
    Represents 3 (fun b => (![s,t] : Fin 2 → ℂ) b • A b) := by
  intro w
  change (word (fun b => (![s,t] : Fin 2 → ℂ) b • A b) w).trace =
    if weight w=1 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0
  rw [word_scale, Matrix.trace_smul, word_scale_product]
  have hw : (word A w).trace = if weight w=1 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0 := h w
  rw [hw]
  split_ifs with h
  · simp [h,hscale]
  · simp

lemma normalizeSecond (X Y : C3) (a : ℂ) (ha : a≠0) (h : Represents 3 ![X,Y]) :
    ∃ X' : C3, Represents 3 ![X',a⁻¹ • Y] := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 5)
  have hsc : s^5*a⁻¹=1 := by rw [hs,mul_inv_cancel₀ ha]
  refine ⟨s • X,?_⟩
  have hh := represents_rescale ![X,Y] s a⁻¹ hsc h
  convert hh using 1
  funext b
  fin_cases b <;> rfl

end SixW
