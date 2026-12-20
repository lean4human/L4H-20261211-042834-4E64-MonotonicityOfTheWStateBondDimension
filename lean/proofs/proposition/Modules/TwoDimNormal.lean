import NilpotentBasis

open Module LinearMap Matrix

namespace SixW

lemma nilpotent2_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hV : Module.finrank ℂ V=2) (f : Module.End ℂ V) (hf : IsNilpotent f) :
    ∃ (b : Basis (Fin 2) ℂ V) (j : ℂ), LinearMap.toMatrix b b f = !![0,j;0,0] := by
  by_cases h0 : f=0
  · exact ⟨Module.finBasisOfFinrankEq ℂ V hV,0,by simp [h0]; ext i k; fin_cases i <;> fin_cases k <;> rfl⟩
  have h2 : f^2=0 := by simpa [hV] using nilpotent_pow_finrank f hf
  obtain ⟨v,hv⟩ : ∃ v : V, f v≠0 := by
    by_contra h
    push Not at h
    exact h0 (LinearMap.ext h)
  have hfv : f (f v)=0 := by
    rw [← Module.End.mul_apply,← pow_two,h2,LinearMap.zero_apply]
  let u : Fin 2 → V := ![f v,v]
  have hl : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have he : g 0 • f v + g 1 • v = 0 := by simpa [u,Fin.sum_univ_two] using hg
    have h1 := congrArg f he
    simp [map_add,map_smul,hfv] at h1
    have h1' : g 1=0 := h1.resolve_right hv
    have h0' : g 0=0 := by
      rw [h1',zero_smul,add_zero] at he
      exact (smul_eq_zero.mp he).resolve_right hv
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank' u hl (by simp [hV])
  have hb : (b : Fin 2 → V)=u := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hu0 : f (b 0)=0 := by simpa [hb,u] using hfv
  have hu1 : f (b 1)=b 0 := by simp [hb,u]
  refine ⟨b,1,?_⟩
  ext i k
  rw [LinearMap.toMatrix_apply]
  fin_cases k
  · change (b.repr (f (b 0))) i = _
    rw [hu0]
    fin_cases i <;> simp
  · change (b.repr (f (b 1))) i = _
    rw [hu1,Basis.repr_self]
    fin_cases i <;> simp

end SixW
