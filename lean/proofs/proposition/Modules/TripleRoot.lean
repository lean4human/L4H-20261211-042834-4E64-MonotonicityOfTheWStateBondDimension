import RepeatedTrace

open Matrix Module LinearMap Polynomial

namespace SixW

lemma triple_root_nil (f : E3) (a : ℂ) (h : f.charpoly.roots={a,a,a}) :
    IsNilpotent (f-a • 1) := by
  have hpoly := (IsAlgClosed.splits f.charpoly).eq_prod_roots_of_monic f.charpoly_monic
  rw [h] at hpoly
  have hpoly' : f.charpoly = (Polynomial.X-Polynomial.C a)^3 := by
    simpa [pow_succ,mul_assoc] using hpoly
  have hh := f.aeval_self_charpoly
  rw [hpoly',map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at hh
  exact ⟨3,hh⟩

lemma scalarPlusNil_trace_pow (g : E3) (a : ℂ) (hg : IsNilpotent (g-a • 1))
    (n : ℕ) : LinearMap.trace ℂ V3 (g^n) = 3*a^n := by
  have hc : Commute g (g-a • (1:E3)) := (Commute.refl g).sub_right (Algebra.commute_algebraMap_right a g)
  have hgn : IsNilpotent (g - algebraMap ℂ E3 a) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hg
  induction n with
  | zero => simp [V3]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent a ((Commute.refl g).pow_left n) hgn, ih,pow_succ]
    ring

lemma tripleRoot_noRep (A : Fin 2 → C3) (h : Represents 3 A) (a : ℂ)
    (hr : (toEnd (A 1)).charpoly.roots={a,a,a}) : False := by
  let f := toEnd (A 1)
  have hn := triple_root_nil f a hr
  have hC := represents_traceConditions _ h
  have htrace : LinearMap.trace ℂ V3 (f^6)=0 := by
    change LinearMap.trace ℂ V3 (toEnd (A 1)^6)=0
    rw [← map_pow]
    exact (Matrix.trace_toLin'_eq (A 1 ^ 6)).trans hC.six
  have he := (scalarPlusNil_trace_pow f a hn 6).symm.trans htrace
  have ha : a=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left (by norm_num))
  rw [ha,zero_smul,sub_zero] at hn
  by_cases hsq : f^2=0
  · have hsq' : (A 1)^2=0 := toEnd.injective (by rw [map_pow,hsq,map_zero])
    obtain ⟨u,v,he⟩ := nilpotent_square_rank _ hsq'
    exact no_outer_representation (by decide) le_rfl A h u v he
  obtain ⟨b,hb⟩ := nilpotent3_basis f hn hsq
  have hrep := changeBasis_represents A h b
  have hrep' := represents_pair_eq _ hrep
  rw [show LinearMap.toMatrix b b (toEnd (A 1))=jordan from hb] at hrep'
  exact jordan_form_not_represents _ hrep'

end SixW
