import UniformPackedJobs

namespace PermanentMod.Uniform.Packed
open Wire Jobs Finset
set_option maxHeartbeats 900000

/-- Every accepted word determines one labelled graph and permutation.
Keeping the sorted edge list records exactly which comparison gets each
of the four incidence ports. -/
theorem decode {k : ℕ} (j : Fin (codeCount k)) (ok : Wire.valid k j=true) :
    ∃ q : Job k, q.1.val=level k j ∧ q.2.1.val=arity k j ∧
      sortedEdges q=List.ofFn (fun i : Fin (level k j) => edgeId k j i) ∧
      (∀ i : Fin q.2.1.val,((pi q) i).val=perm k j i) := by
  classical
  let t := level k j
  let a := arity k j
  obtain ⟨ht,ha,edges,cover,per⟩ := (valid_iff ..).mp ok
  change t<k at ht; change a≤2*t at ha
  have small : a≤2*k := by omega
  have eh (i : Fin t) := edges (⟨i,i.isLt.trans ht⟩ : Fin k)
  have bounds (i : Fin t) : endpoint k j i 0<a ∧ endpoint k j i 1<a := by
    have h := eh i; rw [if_pos i.isLt] at h; exact ⟨h.1,h.2.1⟩
  let pair (i : Fin t) : Edge a := (⟨_,(bounds i).1⟩,⟨_,(bounds i).2⟩)
  have mono : StrictMono (fun i : Fin t => edgeId k j i) := by
    intro l r lt; have h := eh l; rw [if_pos l.isLt] at h; exact h.2.2 r lt
  have inj : Function.Injective pair := by
    intro u v eq; apply mono.injective
    change radix k * (pair u).1.val+(pair u).2.val=radix k*(pair v).1.val+(pair v).2.val
    rw [eq]
  let E₀ := univ.image pair
  have ec : E₀.card=t := (card_image_of_injective _ inj).trans (by simp)
  have cv : vertices E₀=univ := by
    ext i; simp only [mem_univ,iff_true]
    obtain ⟨l,hl⟩ := cover i
    have mem : pair l ∈ E₀ := mem_image_of_mem _ (mem_univ _)
    rcases hl with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨pair l,mem,Fin.ext h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨pair l,mem,Fin.ext h⟩)
  have pb (i : Fin a) := per (⟨i,i.isLt.trans_le small⟩ : Fin (2*k))
  have flim (i : Fin a) : perm k j i<a := by have h := pb i; rw [if_pos i.isLt] at h; exact h.1
  let f (i : Fin a) : Fin a := ⟨perm k j i,flim i⟩
  have fi : Function.Injective f := by
    intro u v eq; by_contra no
    have h := pb u; rw [if_pos u.isLt] at h
    exact h.2 v (fun h => no (Fin.ext h)) (congrArg Fin.val eq)
  let q : Job k := ⟨⟨t,ht⟩,⟨a,by change a<2*t+1; omega⟩,⟨⟨E₀,cv⟩,ec⟩,Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)⟩
  refine ⟨q,rfl,rfl,?_,fun _ => rfl⟩
  let key (i : Fin t) := edgeId k j i
  have mem (u : ℕ) : u ∈ sortedEdges q ↔ u ∈ List.ofFn key := by
    change u ∈ (E₀.image (name q)).sort ↔ _
    rw [Finset.mem_sort,List.mem_ofFn,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_def]
    rfl
  exact List.Perm.eq_of_sortedLE ((E q).val.image (name q)).sortedLT_sort.sortedLE
    mono.sortedLT_ofFn.sortedLE (List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) mono.sortedLT_ofFn.nodup |>.2 mem)

end PermanentMod.Uniform.Packed
