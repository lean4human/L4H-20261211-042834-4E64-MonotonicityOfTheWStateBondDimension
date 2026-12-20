import TwoDimNormal

open Matrix Module LinearMap Polynomial

namespace SixW

lemma gen_restrict_nil (f : E3) (a : ℂ) :
    IsNilpotent
      (f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) a) -
        a • (1 : Module.End ℂ (f.maxGenEigenspace a))) := by
  have hn := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a
  convert hn using 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp [Algebra.algebraMap_eq_smul_one,LinearMap.restrict_apply]
  rfl

lemma repeated_basis (f : E3) (a b : ℂ) (hab : a ≠ b)
    (hroots : f.charpoly.roots = {a,a,b}) :
    ∃ (v : Basis (Fin 3) ℂ V3) (j : ℂ),
      LinearMap.toMatrix v v f = !![a,j,0;0,a,0;0,0,b] := by
  classical
  let P := f.maxGenEigenspace a
  let Q := f.maxGenEigenspace b
  have hp : Module.finrank ℂ P=2 := by
    rw [show P = f.maxGenEigenspace a by rfl, roots_finrank,hroots]
    simp [hab]
  have hq : Module.finrank ℂ Q=1 := by
    rw [show Q = f.maxGenEigenspace b by rfl, roots_finrank,hroots]
    simp [hab, hab.symm]
  have hcompl : IsCompl P Q := (Submodule.isCompl_iff_disjoint P Q
    (by simp [hp,hq,V3])).mpr (f.disjoint_genEigenspace hab ⊤ ⊤)
  let F : Module.End ℂ P := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) a)
  let G : Module.End ℂ Q := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) b)
  have hF : IsNilpotent (F-a • 1) := gen_restrict_nil f a
  have hG : IsNilpotent (G-b • 1) := gen_restrict_nil f b
  obtain ⟨v,j,hv⟩ := nilpotent2_basis hp (F-a • 1) hF
  let w := Module.finBasisOfFinrankEq ℂ Q hq
  have hg : G=b • 1 := by
    apply sub_eq_zero.mp
    simpa [hq] using nilpotent_pow_finrank (G-b • 1) hG
  have hvF : LinearMap.toMatrix v v F = !![a,j;0,a] := by
    have heq : F = (F-a • 1) + a • 1 := by abel
    conv_lhs => rw [heq]
    rw [map_add,hv,map_smul,LinearMap.toMatrix_one]
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  have hwG : LinearMap.toMatrix w w G = !![b] := by
    rw [hg,map_smul,LinearMap.toMatrix_one]
    ext i k
    fin_cases i; fin_cases k; simp
  let e := P.prodEquivOfIsCompl Q hcompl
  let u := (v.prod w).map e
  have he : e.symm.toLinearMap ∘ₗ (f ∘ₗ e.toLinearMap) = F.prodMap G := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply e.injective
    change e (e.symm (f (e (x,y)))) = e (F x,G y)
    rw [e.apply_symm_apply]
    simp [e,Submodule.coe_prodEquivOfIsCompl',F,G]
    rfl
  have hu : LinearMap.toMatrix u u f = fromBlocks !![a,j;0,a] 0 0 !![b] := by
    change LinearMap.toMatrix ((v.prod w).map e) ((v.prod w).map e) f = _
    rw [LinearMap.toMatrix_map_left,LinearMap.toMatrix_map_right,he,
      LinearMap.toMatrix_prodMap,hvF,hwG]
  let w' := u.reindex finSumFinEquiv
  refine ⟨w',j,?_⟩
  ext i k
  rw [LinearMap.toMatrix_apply]
  have HH := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ =>
      M (finSumFinEquiv.symm i) (finSumFinEquiv.symm k)) hu
  rw [LinearMap.toMatrix_apply] at HH
  have he' : (w'.repr (f (w' k))) i =
      (u.repr (f (u (finSumFinEquiv.symm k)))) (finSumFinEquiv.symm i) := by simp [w']
  rw [he',HH]
  fin_cases i <;> fin_cases k <;> rfl

end SixW
