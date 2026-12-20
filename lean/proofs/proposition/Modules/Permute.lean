import ShiftedConditions
import Acyclic

open Matrix

namespace SixW

noncomputable def permMat (e : Fin 3 ≃ Fin 3) (M : C3) : C3 :=
  M.submatrix e e

lemma permMat_trace (e : Fin 3 ≃ Fin 3) (M : C3) : (permMat e M).trace = M.trace := by
  unfold permMat Matrix.trace Matrix.diag
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

lemma perm_word (e : Fin 3 ≃ Fin 3) (A : Fin 2 → C3)
    {n : ℕ} (w : Fin n → Fin 2) :
    word (fun b => permMat e (A b)) w = permMat e (word A w) := by
  let F := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  change word (fun b => F (A b)) w = F (word A w)
  induction n with
  | zero => simp [word]
  | succ n ih =>
      simp only [word, List.ofFn_succ, List.prod_cons]
      change F (A (w 0)) * word (fun b => F (A b)) (fun i => w i.succ) =
        F (A (w 0) * word A (fun i => w i.succ))
      rw [ih, map_mul]

lemma represents_perm (e : Fin 3 ≃ Fin 3) (A : Fin 2 → C3)
    (h : Represents 3 A) : Represents 3 (fun b => permMat e (A b)) := by
  intro w
  change (word (fun b => permMat e (A b)) w).trace = _
  rw [perm_word, permMat_trace]
  exact h w

end SixW
