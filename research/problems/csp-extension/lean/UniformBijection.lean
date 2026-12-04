import UniformDecode

namespace PermanentMod.Uniform.Packed
open Wire Jobs Finset

theorem index_onto {k} (j : Fin (codeCount k)) (ok : valid k j=true) :
    ∃ q : Job k,index q=j := by
  obtain ⟨q,t,a,ed,per⟩ := decode j ok
  obtain ⟨_,_,edges,_,ps⟩ := (valid_iff ..).mp ok
  refine ⟨q,ext ?_⟩
  intro i
  have wi := i.isLt
  unfold width at wi
  by_cases z : i.val=0
  · simpa only [z] using (show ∀ l : ℕ,l=0 → Wire.fieldAt k (index q) l=Wire.fieldAt k j l from
      fun l eq => eq ▸ ((level_index q).trans t)) i.val z
  by_cases one : i.val=1
  · rw [one]; exact (arity_index q).trans a
  by_cases small : i.val<2+2*k
  · let e := (i.val-2)/2
    let s := (i.val-2)%2
    have he : e<k := by dsimp [e]; omega
    have hs : s≤1 := by dsimp [s]; omega
    have idx : i.val=2+2*e+s := by dsimp [e,s]; omega
    rw [idx]
    change endpoint k (index q) e s=endpoint k j e s
    rw [end_index q e s he hs,ed]
    have hh := edges (⟨e,he⟩ : Fin k)
    by_cases inside : e<level k j
    · rw [if_pos inside] at hh
      have E : (List.ofFn (fun l : Fin (level k j) => edgeId k j l)).getD e 0=edgeId k j e := by
        simp [List.getD_eq_getElem?_getD,inside]
      have lo : endpoint k j e 1<radix k := Nat.mod_lt _ (by unfold radix; omega)
      rw [E]; rcases (show s=0 ∨ s=1 by omega) with h|h <;> rw [h] <;>
        simp [edgeId,Nat.add_comm (radix k*_ ) _, Nat.add_mul_div_left _ _ (by unfold radix; omega : 0<radix k),Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo]
    · rw [if_neg inside] at hh
      have E : (List.ofFn (fun l : Fin (level k j) => edgeId k j l)).getD e 0=0 := by
        simp [List.getD_eq_getElem?_getD,inside]
      rw [E]; rcases (show s=0 ∨ s=1 by omega) with h|h <;> rw [h] <;> simp [hh.1,hh.2]
  · let l := i.val-(2+2*k)
    have hl : l<2*k := by dsimp [l]; omega
    rw [show i.val=2+2*k+l by dsimp [l]; omega]
    change perm k (index q) l=perm k j l
    rw [perm_index q l hl]
    split_ifs with h
    · exact per ⟨l,h⟩
    · have hh := ps (⟨l,hl⟩ : Fin (2*k))
      rw [if_neg (show ¬l<arity k j by rwa [←a])] at hh
      exact hh.symm

theorem index_inj (k : ℕ) : Function.Injective (@index k) := by
  rintro q r H
  have h₁ := (level_index q).symm.trans (H ▸ level_index r)
  have h₂ := (arity_index q).symm.trans (H ▸ arity_index r)
  obtain ⟨t,a,e,p⟩ := q
  obtain ⟨t',a',e',p'⟩ := r
  dsimp only at h₁ h₂
  obtain rfl := (Fin.ext h₁ : t=t')
  obtain rfl := (Fin.ext h₂ : a=a')
  let q : Job k := ⟨t,a,e,p⟩
  let r : Job k := ⟨t,a,e',p'⟩
  change index q=index r at H
  have em (i : Fin t.val) : (edgeEquiv q i).val=(edgeEquiv r i).val := by
    have hq := endpoints q i
    rw [H] at hq
    exact Prod.ext (Fin.ext (hq.1.symm.trans (endpoints r i).1)) (Fin.ext (hq.2.symm.trans (endpoints r i).2))
  have eq : e=e' := by
    apply Subtype.ext; apply Subtype.ext; ext v
    constructor
    · intro hv; obtain ⟨i,hi⟩ := (edgeEquiv q).surjective ⟨v,hv⟩
      have mem := (edgeEquiv r i).property
      rw [←em i,hi] at mem; exact mem
    · intro hv; obtain ⟨i,hi⟩ := (edgeEquiv r).surjective ⟨v,hv⟩
      have mem := (edgeEquiv q i).property
      rw [em i,hi] at mem; exact mem
  have pe : p=p' := by
    ext i
    have hi := i.isLt; have ha := a.isLt; have ht := t.isLt
    have l : i.val<2*k := by omega
    have left := perm_index q i l
    rw [H,perm_index r i l,dif_pos hi,dif_pos hi] at left
    exact left.symm
  cases eq; cases pe; rfl

noncomputable def acceptedEquiv (k : ℕ) : Job k ≃ {j : Fin (codeCount k) // valid k j=true} :=
  Equiv.ofBijective (fun q => ⟨index q,valid_index q⟩)
    ⟨fun _ _ h => index_inj k (congrArg Subtype.val h),
      fun j => by obtain ⟨q,h⟩ := index_onto j.val j.property; exact ⟨q,Subtype.ext h⟩⟩

theorem accepted_count (k : ℕ) :
    Fintype.card {j : Fin (codeCount k) // valid k j=true} ≤ jobBound k :=
  (Fintype.card_congr (acceptedEquiv k)).symm.le.trans (job_count k)

end PermanentMod.Uniform.Packed
