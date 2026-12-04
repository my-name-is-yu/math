import UniformValid

set_option maxHeartbeats 1200000
namespace PermanentMod.Uniform.Packed
open Wire Jobs Finset

theorem edge_key {k} (q : Job k) (i : Fin q.1.val) :
    name q (edgeEquiv q i).val=(sortedEdges q).getD i.val 0 := by
  let s := (E q).val.image (name q)
  have h : s.card=q.1.val := (Finset.card_image_of_injective _ (name_inj q)).trans q.2.2.1.property
  let v : ↥s := s.orderIsoOfFin h i
  have state : name q (edgeEquiv q i).val=v.val := by
    exact congrArg Subtype.val ((Equiv.ofBijective _ (imageBij q)).apply_symm_apply v)
  rw [state]
  have lt : i.val<(sortedEdges q).length := (sorted_length q).symm ▸ i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
  rfl

theorem endpoints {k} (q : Job k) (i : Fin q.1.val) :
    endpoint k (index q) i 0=(edgeEquiv q i).val.1.val ∧
    endpoint k (index q) i 1=(edgeEquiv q i).val.2.val := by
  have ha : q.2.1.val<radix k := by have := q.2.1.isLt; have := q.1.isLt; unfold radix; omega
  have ht := i.isLt.trans q.1.isLt
  rw [end_index q _ _ ht (by decide),end_index q _ _ ht (by decide)]
  simp only [if_true,if_false,Nat.one_ne_zero]
  rw [←edge_key q i,name,Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ((edgeEquiv q i).val.2.isLt.trans ha)]
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((edgeEquiv q i).val.2.isLt.trans ha)]


theorem increasing {k} (q : Job k) : StrictMono fun i : Fin q.1.val => edgeId k (index q) i := by
  intro i j hij
  change edgeId k (index q) i.val<edgeId k (index q) j.val
  rw [id_index q (i.isLt.trans q.1.isLt),id_index q (j.isLt.trans q.1.isLt)]
  have hi : i.val<(sortedEdges q).length := i.isLt.trans_eq (sorted_length q).symm
  have hj : j.val<(sortedEdges q).length := j.isLt.trans_eq (sorted_length q).symm
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
  exact ((E q).val.image (name q)).sortedLT_sort (show (⟨i.val,hi⟩ : Fin (sortedEdges q).length)<⟨j.val,hj⟩ from hij)

theorem valid_index {k} (q : Job k) : valid k (index q)=true := by
  rw [valid_iff]; unfold Good; rw [level_index,arity_index]; unfold GoodAt
  have ht := q.1.isLt
  have ha := q.2.1.isLt
  have small : q.2.1.val≤2*k := by omega
  refine ⟨ht,by omega,?_,?_,?_⟩
  · intro e; split_ifs with h
    · let i : Fin q.1.val := ⟨_,h⟩
      have edge := endpoints q i
      exact ⟨by change endpoint k (index q) i 0<_; rw [edge.1]; exact (edgeEquiv q i).val.1.isLt,by change endpoint k (index q) i 1<_; rw [edge.2]; exact (edgeEquiv q i).val.2.isLt,
        fun l hl => increasing q (show i<l from hl)⟩
    · have none : (sortedEdges q).getD e.val 0=0 := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [sorted_length]; omega : (sortedEdges q).length≤e.val)]
      rw [end_index q _ _ e.isLt (by decide),end_index q _ _ e.isLt (by decide),none]; simp
  · intro i
    have hi : i ∈ vertices (E q).val := by rw [(E q).property]; simp
    simp only [vertices,mem_union,mem_image] at hi
    rcases hi with ⟨p,hp,hh⟩|⟨p,hp,hh⟩
    all_goals obtain ⟨l,hl⟩ := (edgeEquiv q).surjective ⟨p,hp⟩
    · exact ⟨l,Or.inl (by rw [(endpoints q l).1,hl,hh])⟩
    · exact ⟨l,Or.inr (by rw [(endpoints q l).2,hl,hh])⟩
  · intro i; split_ifs with h
    · rw [perm_index q _ i.isLt,dif_pos h]
      refine ⟨(pi q _).isLt,fun l ne => ?_⟩
      rw [perm_index q _ (l.isLt.trans_le small),dif_pos l.isLt]
      exact fun eq => ne (congrArg Fin.val ((pi q).injective (Fin.ext eq)))
    · rw [perm_index q _ i.isLt,dif_neg h]

end PermanentMod.Uniform.Packed
