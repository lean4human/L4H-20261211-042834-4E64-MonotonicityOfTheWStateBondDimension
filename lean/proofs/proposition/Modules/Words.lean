import Pairing

open Matrix

namespace SixW

def word (A : Fin 2 → C3) {n : ℕ} (w : Fin n → Fin 2) : C3 :=
  (List.ofFn fun i => A (w i)).prod

def weight {n : ℕ} (w : Fin n → Fin 2) : ℕ := ∑ i, (w i).val

lemma word_append (A : Fin 2 → C3) {m n : ℕ} (u : Fin m → Fin 2) (v : Fin n → Fin 2) :
    word A (Fin.append u v) = word A u * word A v := by
  unfold word
  change (List.ofFn (A ∘ Fin.append u v)).prod = _
  rw [show A ∘ Fin.append u v = Fin.append (A ∘ u) (A ∘ v) by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]]
  rw [List.ofFn_fin_append, List.prod_append]
  rfl

lemma weight_append3 (u v : Fin 3 → Fin 2) :
    weight (Fin.append u v) = weight u + weight v := by decide +revert +kernel

def highWord : Fin 4 → (Fin 3 → Fin 2) := ![![1,1,1], ![0,1,1], ![1,0,1], ![1,1,0]]

lemma highWeight : ∀ i, 2 ≤ weight (highWord i) := by decide +kernel

theorem highWords_dependent (A : Fin 2 → C3) (h : Represents 3 A) :
    ¬LinearIndependent ℂ (fun i => word A (highWord i)) := by
  let S := Submodule.span ℂ (Set.range (fun w : Fin 3 → Fin 2 => word A w))
  have hpair (u v : Fin 3 → Fin 2) : tracePair (word A u) (word A v) =
      if weight u + weight v = 1 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0 := by
    have hw := h (Fin.append u v)
    change (word A (Fin.append u v)).trace =
      (if weight (Fin.append u v) = 1 then _ else 0) at hw
    simpa only [tracePair_apply, word_append, weight_append3] using hw
  have ha0 : weight (![0,0,0] : Fin 3 → Fin 2) = 0 := by decide +kernel
  have hb1 : weight (![0,0,1] : Fin 3 → Fin 2) = 1 := by decide +kernel
  have hc : (((1 / Real.sqrt 6 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply four_radical_dependent S (word A ![0,0,0]) (word A ![0,0,1])
    (Submodule.subset_span ⟨_,rfl⟩) (Submodule.subset_span ⟨_,rfl⟩)
    (by rw [hpair, ha0]; norm_num) (by simp [hpair, ha0, hb1])
  intro i
  refine ⟨Submodule.subset_span ⟨_,rfl⟩, ?_⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u,rfl⟩
    rw [hpair, ite_eq_right]
    have hd := highWeight i
    omega
  · simp
  · intro p q hp hq hp' hq'
    change tracePair (p+q) _ = 0
    rw [map_add, LinearMap.add_apply, hp', hq', add_zero]
  · intro s p hp hp'
    change tracePair (s • p) _ = 0
    rw [map_smul, LinearMap.smul_apply, hp', smul_zero]

end SixW
