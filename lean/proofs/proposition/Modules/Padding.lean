import Transport

open Matrix

namespace SixW

def pad {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := fromBlocks M 0 0 0

lemma pad_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    (pad (A*B) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) = pad A * pad B := by
  simp [pad, fromBlocks_multiply]

lemma pad_trace {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (pad (n:=n) A).trace = A.trace := by
  simp [pad, trace, diag, Fintype.sum_sum_type]

lemma pad_prod {m n : ℕ} (L : List (Matrix (Fin m) (Fin m) ℂ)) (h : L ≠ []) :
    (L.map (pad (n:=n))).prod = pad L.prod := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l; simp
    · simp only [List.map_cons,List.prod_cons,ih hl,pad_mul]

lemma reindex_trace {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e).trace = A.trace := by
  unfold Matrix.reindex Matrix.trace Matrix.diag
  exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)

theorem pad_representation {d : ℕ} (hd : d ≤ 3)
    (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (h : Represents d A) :
    ∃ B : Fin 2 → C3, Represents 3 B := by
  let e : Fin d ⊕ Fin (3-d) ≃ Fin 3 := finSumFinEquiv.trans (finCongr (by omega))
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨fun b => F (pad (A b)),?_⟩
  intro w
  let L := List.ofFn fun i => A (w i)
  have hL : L ≠ [] := by
    intro hh
    have hlen := congrArg List.length hh
    simp [L] at hlen
  have hmap : List.ofFn (fun i => F (pad (A (w i)))) =
      (L.map (pad (n:=3-d))).map F := by
    simp only [L,List.map_ofFn]
    rfl
  rw [hmap,← map_list_prod F,pad_prod L hL]
  change (Matrix.reindex e e (pad L.prod)).trace = _
  rw [reindex_trace,pad_trace]
  exact h w

end SixW
