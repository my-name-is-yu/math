import Front0_0
namespace FieldCode
set_option maxRecDepth 8192
theorem no_code (cs : List V) (size : cs.length = 12) (h : Good cs) : False := by
  obtain ⟨t₁,s₁,h₁⟩ := pivot (u := 16) (old := []) (rest := cs) (by decide) (by simp) h
  obtain ⟨t₂,s₂,h₂⟩ := pivot (u := 8) (old := [16]) (rest := t₁) (by decide) (by decide) h₁
  obtain ⟨t₃,s₃,h₃⟩ := pivot (u := 4) (old := [8,16]) (rest := t₂) (by decide) (by decide) h₂
  obtain ⟨t₄,s₄,h₄⟩ := pivot (u := 2) (old := [4,8,16]) (rest := t₃) (by decide) (by decide) h₃
  obtain ⟨t₅,s₅,h₅⟩ := pivot (u := 1) (old := [2,4,8,16]) (rest := t₄) (by decide) (by decide) h₄
  let less (a b : V) := decide (a ≤ b)
  let tail := t₅.mergeSort less
  have perm : tail.Perm t₅ := List.mergeSort_perm _ _
  have length : tail.length = 7 := by rw [perm.length_eq]; omega
  have sorted : tail.Pairwise (· ≤ ·) := by
    have sr := List.pairwise_mergeSort (le := less)
      (fun a b c hab hbc => decide_eq_true (BitVec.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simpa [less] using BitVec.le_total a b) t₅
    exact sr.imp (fun h => of_decide_eq_true h)
  have full : Good ([1,2,4,8,16]++tail) := by
    intro v hv
    have eq := (perm.filter (dot v)).length_eq
    unfold score at eq
    rw [append_score,show score v tail = score v t₅ from eq,← append_score]
    exact h₅ v hv
  have ft := reach 5 0 rfl tail length sorted full
  have zero (xs : List V) : xs.map (cut 0) = List.replicate xs.length 0 := by
    have e : ∀ x : Fin 32, cut 0 (.ofFin x) = 0 := by decide
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,ih,e x.toFin]
  rw [zero,length] at ft
  exact Bool.noConfusion (node0_0.symm.trans ft)

#print axioms no_code
end FieldCode
