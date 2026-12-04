import Core.Av321Placement
namespace Av321Compiler
open Equiv Finset AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ}
variable (A : Matrix (Fin n) (Fin n) R)

/-- A matching of just the local rows. The set equality checks every unused
wire at both ends. Local edges are read in increasing order. -/
structure Flow where
  rows : Finset (Index A)
  cols : Finset (Index A)
  matching : rows ≃o cols
  wireBalance : rowsᶜ.image (rk A) = colsᶜ.image (ck A)
  localKeys : ∀ r : rows, rk A r.val ≠ ck A (matching r).val
  allowed : ∀ r : rows, board A r.val (matching r).val ≠ 0

private def wires (F : Flow A) : ↥(F.rowsᶜ : Finset _) ≃ ↥(F.colsᶜ : Finset _) :=
  let er := Equiv.Set.image (rk A) (↑(F.rowsᶜ : Finset _) : Set (Index A)) (rk_mono A).injective
  let ec := Equiv.Set.image (ck A) (↑(F.colsᶜ : Finset _) : Set (Index A)) (ck_mono A).injective
  (er.trans (Equiv.setCongr (by simpa only [←Finset.coe_image] using congrArg (fun u : Finset ℕ => (↑u : Set ℕ)) F.wireBalance))).trans ec.symm

private theorem wires_key (F : Flow A) (i : ↥(F.rowsᶜ : Finset _)) :
    ck A (wires A F i).val = rk A i.val := by
  let ec := Equiv.Set.image (ck A) (↑(F.colsᶜ : Finset _) : Set (Index A)) (ck_mono A).injective
  have e := ec.apply_symm_apply
  change (ec (ec.symm _)).val = _
  simp
  rfl

private def absorb {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) : (s ⊕ (sᶜ : Finset α)) ≃ α :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ s))

def Flow.placement (F : Flow A) : Perm (Index A) :=
  ((absorb F.rows).symm.trans (F.matching.toEquiv.sumCongr (wires A F))).trans (absorb F.cols)

theorem Flow.local_apply (F : Flow A) (i : F.rows) :
    F.placement A i.val = (F.matching i).val := by
  change F.placement A ((absorb _) (Sum.inl i))=_
  simp only [Flow.placement,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
    Sum.map_inl]; rfl

theorem Flow.wire_apply (F : Flow A) (i : ↥(F.rowsᶜ : Finset _)) :
    ck A (F.placement A i.val)=rk A i.val := by
  change ck A (F.placement A ((absorb _) (Sum.inr i)))=_
  simp only [Flow.placement,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
    Sum.map_inr]
  exact wires_key A F i

theorem Flow.localRows_eq (F : Flow A) : localRows A (F.placement A) = F.rows := by
  ext i
  simp only [localRows,mem_filter,mem_univ,true_and]
  by_cases h : i∈F.rows
  · have hh := F.localKeys ⟨i,h⟩
    rw [show F.placement A i=(F.matching ⟨i,h⟩).val from F.local_apply A ⟨i,h⟩]
    exact iff_of_true hh h
  · exact iff_of_false (not_not_intro (F.wire_apply A ⟨i,mem_compl.mpr h⟩).symm) h

theorem Flow.mem_placements [Nontrivial R] (F : Flow A) : F.placement A ∈ placements A := by
  have support (i) : board A i (F.placement A i) ≠ 0 := by
    by_cases hi : i∈F.rows
    · rw [show F.placement A i=(F.matching ⟨i,hi⟩).val from F.local_apply A ⟨i,hi⟩]
      exact F.allowed ⟨i,hi⟩
    · have w := F.wire_apply A ⟨i,mem_compl.mpr hi⟩
      change keyedEntry _ _ (rk A i) (ck A (F.placement A i)) ≠ 0
      rw [w]; simp [keyedEntry]
  apply mem_filter.mpr
  refine ⟨(supported_iff_sorted A _ support).mpr ?_,support⟩
  intro i hi j hj lt
  have memloc (z) (h : z∈locals A (F.placement A)) : z∈F.rows := by
    rw [←F.localRows_eq A]; simpa [locals,localRows] using h
  have a := memloc i hi; have b := memloc j hj
  rw [show F.placement A i=(F.matching ⟨i,a⟩).val from F.local_apply A ⟨i,a⟩,
      show F.placement A j=(F.matching ⟨j,b⟩).val from F.local_apply A ⟨j,b⟩]
  exact F.matching.strictMono (show (⟨i,a⟩ : F.rows)<⟨j,b⟩ from lt)

theorem Flow.weight_eq (F : Flow A) :
    globalWeight A (F.placement A) = ∏ i : F.rows, board A i.val (F.matching i).val := by
  unfold globalWeight weight
  rw [← (absorb F.rows).prod_comp,Fintype.prod_sum_type]
  have w (i : ↥(F.rowsᶜ : Finset _)) : board A i.val (F.placement A i.val) = 1 := by
    change keyedEntry _ _ (rk A i.val) (ck A (F.placement A i.val)) = 1
    rw [F.wire_apply]; simp [keyedEntry]
  change (∏ i : F.rows, board A i.val (F.placement A i.val)) *
    (∏ i : ↥(F.rowsᶜ : Finset _), board A i.val (F.placement A i.val))=_
  simp_rw [w,F.local_apply]; simp

end
end Av321Compiler
