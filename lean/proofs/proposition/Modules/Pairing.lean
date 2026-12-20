import JordanLower
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

open Matrix

namespace SixW

noncomputable def tracePair : LinearMap.BilinForm ℂ C3 where
  toFun x :=
    { toFun := fun y => (x*y).trace
      map_add' := by simp [mul_add, Matrix.trace_add]
      map_smul' := by simp [Matrix.trace_smul] }
  map_add' := by intro a b; ext y; simp [add_mul, Matrix.trace_add]
  map_smul' := by intro a b; ext y; simp [Matrix.trace_smul]

@[simp] lemma tracePair_apply (x y : C3) : tracePair x y = (x*y).trace := rfl

lemma tracePair_nondegenerate : tracePair.Nondegenerate := by
  constructor
  · intro x hx
    apply Matrix.ext_iff_trace_mul_right.mpr
    simpa using hx
  · intro y hy
    apply Matrix.ext_iff_trace_mul_left.mpr
    simpa using hy

lemma tracePair_disjoint (a b : C3) (ha : tracePair a a = 0)
    (hab : tracePair a b ≠ 0) :
    Disjoint (Submodule.span ℂ (Set.range (![a,b] : Fin 2 → C3)))
      (tracePair.orthogonal (Submodule.span ℂ (Set.range (![a,b] : Fin 2 → C3)))) := by
  let v : Fin 2 → C3 := ![a,b]
  let U := Submodule.span ℂ (Set.range v)
  apply disjoint_iff_inf_le.mpr
  intro x hx
  have hxa := LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2 a
    (Submodule.subset_span ⟨0,rfl⟩ : a ∈ U)
  have hxb := LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2 b
    (Submodule.subset_span ⟨1,rfl⟩ : b ∈ U)
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx.1
  have he : g 0 • a + g 1 • b = x := by simpa [Fin.sum_univ_two, v] using hg
  have hg1 : g 1 = 0 := by
    rw [← he, map_add, map_smul, map_smul, ha, smul_zero, zero_add, smul_eq_mul] at hxa
    exact (mul_eq_zero.mp hxa).resolve_right hab
  have hg0 : g 0 = 0 := by
    rw [← he, hg1, zero_smul, add_zero, map_smul, smul_eq_mul] at hxb
    exact (mul_eq_zero.mp hxb).resolve_right (by
      simpa [tracePair_apply, Matrix.trace_mul_comm b a] using hab)
  simp [← he, hg0, hg1]

lemma tracePair_two_independent (a b : C3) (ha : tracePair a a = 0)
    (hab : tracePair a b ≠ 0) : LinearIndependent ℂ (![a,b] : Fin 2 → C3) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have h1 := congrArg (tracePair a) hg
  rw [map_add, map_smul, map_smul, ha, smul_zero, zero_add, smul_eq_mul, map_zero] at h1
  have h1' : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hab
  have h0 := congrArg (tracePair b) hg
  rw [h1', zero_smul, add_zero, map_smul, smul_eq_mul, map_zero] at h0
  have h0' : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right (by
    simpa [tracePair_apply, Matrix.trace_mul_comm b a] using hab)
  fin_cases i <;> assumption

theorem four_radical_dependent (S : Submodule ℂ C3) (a b : C3)
    (haS : a ∈ S) (hbS : b ∈ S) (ha : tracePair a a = 0) (hab : tracePair a b ≠ 0)
    (f : Fin 4 → C3) (hf : ∀ i, f i ∈ S ⊓ tracePair.orthogonal S) :
    ¬LinearIndependent ℂ f := by
  intro hi
  let T := Submodule.span ℂ (Set.range f)
  let U := Submodule.span ℂ (Set.range (![a,b] : Fin 2 → C3))
  have ht : Module.finrank ℂ T = 4 := by
    simpa [T] using finrank_span_eq_card hi
  have hu : Module.finrank ℂ U = 2 := by
    simpa [U] using finrank_span_eq_card (tracePair_two_independent _ _ ha hab)
  have hT : T ≤ S ⊓ tracePair.orthogonal S := Submodule.span_le.mpr (by
    rintro x ⟨i,rfl⟩
    exact hf i)
  have hU : U ≤ S := Submodule.span_le.mpr (by
    rintro x ⟨i,rfl⟩
    fin_cases i <;> assumption)
  have hOrth : T ≤ tracePair.orthogonal U :=
    hT.trans (inf_le_right.trans (LinearMap.BilinForm.orthogonal_le hU))
  have hd : Disjoint U T := (tracePair_disjoint _ _ ha hab).mono_right hOrth
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [hd.eq_bot, finrank_bot, add_zero, hu, ht] at hdim
  have hsv : Module.finrank ℂ (U ⊔ T : Submodule ℂ C3) ≤ Module.finrank ℂ S :=
    Submodule.finrank_mono (sup_le hU (hT.trans inf_le_left))
  have htv : Module.finrank ℂ T ≤ Module.finrank ℂ (tracePair.orthogonal S) :=
    Submodule.finrank_mono (hT.trans inf_le_right)
  rw [LinearMap.BilinForm.finrank_orthogonal tracePair_nondegenerate] at htv
  have h9 : Module.finrank ℂ C3 = 9 := by simp [C3, Module.finrank_matrix]
  omega

end SixW
