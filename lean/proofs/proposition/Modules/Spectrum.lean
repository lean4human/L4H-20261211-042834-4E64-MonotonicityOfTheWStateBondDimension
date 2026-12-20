import Padding
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

open Matrix Module LinearMap Polynomial

namespace SixW

abbrev V3 := Fin 3 → ℂ
abbrev E3 := Module.End ℂ V3
abbrev toEnd : C3 ≃ₐ[ℂ] E3 := Matrix.toLinAlgEquiv'

lemma roots_three (f : E3) : ∃ a b c : ℂ, f.charpoly.roots = {a,b,c} := by
  apply Multiset.card_eq_three.mp
  rw [(IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots.symm]
  simp [LinearMap.charpoly_natDegree, V3]

lemma hasEigenvalue_of_roots (f : E3) {a : ℂ} (ha : a ∈ f.charpoly.roots) :
    f.HasEigenvalue a := (Module.End.hasEigenvalue_iff_isRoot_charpoly f a).mpr
      (Polynomial.isRoot_of_mem_roots ha)

lemma roots_finrank (f : E3) (a : ℂ) :
    Module.finrank ℂ (f.maxGenEigenspace a) = f.charpoly.roots.count a := by
  classical
  rw [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.count_roots]

lemma changeBasis_represents (A : Fin 2 → C3) (hA : Represents 3 A)
    (b : Basis (Fin 3) ℂ V3) :
    Represents 3 (fun i => LinearMap.toMatrix b b (toEnd (A i))) := by
  let F := toEnd.trans (LinearMap.toMatrixAlgEquiv b)
  intro w
  have hf (n : ℕ) (l : Fin n → Fin 2) : word (fun i => F (A i)) l = F (word A l) := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
        simp only [word, List.ofFn_succ,List.prod_cons]
        change F (A (l 0)) * word (fun i => F (A i)) (fun i => l i.succ) =
          F (A (l 0)*word A (fun i => l i.succ))
        rw [ih,map_mul]
  change (word (fun i => F (A i)) w).trace = _
  rw [hf, Matrix.trace_map F]
  exact hA w

lemma distinctEigenbasis (f : E3) (y : Fin 3 → ℂ) (hi : Function.Injective y)
    (hy : ∀ i, f.HasEigenvalue (y i)) :
    ∃ b : Basis (Fin 3) ℂ V3, LinearMap.toMatrix b b f = diagonal y := by
  classical
  choose v hv using fun i => (hy i).exists_hasEigenvector
  have hl := f.eigenvectors_linearIndependent' y hi v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v hl (by simp [V3])
  have hb : (b : Fin 3 → V3)=v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨b,?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  have ht := Module.End.mem_eigenspace_iff.mp (hv j).1
  have hB : f (b j)=y j • b j := by simpa only [hb] using ht
  rw [hB,map_smul,Basis.repr_self]
  simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
  split_ifs with h
  · rw [h]
  · rfl

end SixW
