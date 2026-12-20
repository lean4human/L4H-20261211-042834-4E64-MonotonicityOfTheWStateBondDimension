import Spectrum

open Matrix Module LinearMap Polynomial

namespace SixW

lemma nilpotent_pow_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (h : IsNilpotent f) :
    f ^ Module.finrank ℂ V = 0 := by
  have hp : f.charpoly = Polynomial.X ^ Module.finrank ℂ V := h.charpoly_eq_X_pow_finrank
  simpa [hp] using f.aeval_self_charpoly

lemma nilpotent3_basis (f : E3) (hf : IsNilpotent f) (h2 : f^2 ≠ 0) :
    ∃ b : Basis (Fin 3) ℂ V3, LinearMap.toMatrix b b f = jordan := by
  have h3 : f^3=0 := by simpa [V3] using nilpotent_pow_finrank f hf
  obtain ⟨v,hv⟩ : ∃ v : V3, (f^2) v ≠ 0 := by
    by_contra h
    push Not at h
    apply h2
    apply LinearMap.ext
    exact h
  let u : Fin 3 → V3 := ![(f^2) v,f v,v]
  have hfv : f ((f^2) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', show (2+1:ℕ)=3 by decide,h3,LinearMap.zero_apply]
  have hl : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have he : g 0 • (f^2) v + g 1 • f v + g 2 • v = 0 := by
      simpa [u,Fin.sum_univ_three] using hg
    have h₂ := congrArg (fun t : V3 => (f^2) t) he
    simp only [map_add,map_smul,map_zero,← Module.End.mul_apply] at h₂
    have ha : f^2*f^2=0 := by rw [← pow_add,show (2+2:ℕ)=3+1 by decide,pow_add,h3,zero_mul]
    rw [ha,← pow_succ,h3,LinearMap.zero_apply,smul_zero,smul_zero,zero_add,zero_add] at h₂
    have h₂' : g 2=0 := (smul_eq_zero.mp h₂).resolve_right hv
    have h₁ := congrArg f he
    simp [map_add,map_smul,hfv,h₂',← Module.End.mul_apply,← pow_two] at h₁
    have h₁' : g 1=0 := h₁.resolve_right hv
    have h₀ : g 0=0 := by
      rw [h₁',h₂',zero_smul,zero_smul,add_zero,add_zero] at he
      exact (smul_eq_zero.mp he).resolve_right hv
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank' u hl (by simp [V3])
  have hb : (b : Fin 3 → V3) = u := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hu0 : f (b 0)=0 := by simpa only [hb,u,Matrix.cons_val_zero] using hfv
  have hu1 : f (b 1)=b 0 := by simp [hb,u,← Module.End.mul_apply,pow_two]
  have hu2 : f (b 2)=b 1 := by simp [hb,u]
  refine ⟨b,?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j
  all_goals dsimp only
  · change (b.repr (f (b 0))) i = jordan i 0
    rw [hu0]
    fin_cases i <;> simp [jordan]
  · change (b.repr (f (b 1))) i = jordan i 1
    rw [hu1,Basis.repr_self]
    fin_cases i <;> simp [jordan]
  · change (b.repr (f (b 2))) i = jordan i 2
    rw [hu2,Basis.repr_self]
    fin_cases i <;> simp [jordan]

lemma nilpotent_square_rank (Y : C3) (hY : Y^2=0) :
    ∃ u v : Fin 3 → ℂ, Y=Matrix.vecMulVec u v := by
  let f := toEnd Y
  have hf : f^2=0 := by rw [← map_pow,hY,map_zero]
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    simp only [LinearMap.mem_ker,← Module.End.mul_apply,← pow_two,hf,LinearMap.zero_apply]
  have hdim := f.finrank_range_add_finrank_ker
  have hle' := Submodule.finrank_mono hle
  have hr : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
    have h3r : Module.finrank ℂ V3 = 3 := by simp [V3]
    rw [h3r] at hdim
    omega
  by_cases hz : Y=0
  · exact ⟨0,0,by simp [hz]⟩
  have hn : LinearMap.range f ≠ ⊥ := by
    simp only [ne_eq, LinearMap.range_eq_bot]
    intro he
    exact hz (toEnd.injective (he.trans (map_zero toEnd).symm))
  have hd1 : Module.finrank ℂ (LinearMap.range f)=1 := by
    have hp : 0 < Module.finrank ℂ (LinearMap.range f) := by
      by_contra! he
      exact hn (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range f) hd1
  let u : V3 := b 0
  let v : Fin 3 → ℂ := fun j => b.repr ⟨Y.col j,⟨Pi.single j 1,by simp [f,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single]⟩⟩ 0
  refine ⟨u,v,?_⟩
  ext i j
  have H := b.sum_repr ⟨Y.col j,⟨Pi.single j 1,by simp [f,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single]⟩⟩
  simp only [Fin.sum_univ_one] at H
  have HE := congrArg (fun x : LinearMap.range f => x.val i) H
  simpa [u,v,Matrix.vecMulVec_apply,mul_comm,Matrix.col] using HE.symm

end SixW
