import Core.Av321Cuts
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)

lemma positive_time : 0<timeCount A := by simp [timeCount,program]
lemma home_iff {i : ℕ} : i∈home n n ↔ i<n*n ∧ i%n=0 := by
  constructor
  · intro hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have lt := mem_range.mp hj
    exact ⟨Nat.mul_lt_mul_of_pos_right lt (Nat.zero_lt_of_lt lt),by simp⟩
  · rintro ⟨hi,hm⟩; have hn : 0<n := by by_contra! h; simp_all
    exact mem_image.mpr ⟨i/n,mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr hi),by
      simpa [hm] using Nat.div_add_mod' i n⟩

lemma hole_mem {i : ℕ} : i∈holes n ↔ i<width n ∧ i%n≠0 := by simp [holes,width]

lemma rk_image (z : ℕ) :
    (∃ r, rk A r=z) ↔ z<timeCount A*stride n+width n ∧ z∉home n n := by
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨rk_bound A r,?_⟩
    simp only [rk,rowKey]
    split_ifs with h
    · rw [List.getElem?_eq_getElem h]; have := hole_mem.mp (List.getElem_mem (l:=holes n) h)
      simp [home_iff,this.2]
    · rw [home_iff]; omega
  · rintro ⟨h,z0⟩
    by_cases hz : z<width n
    · have hm : z∈holes n := hole_mem.mpr ⟨hz,fun hm => z0 (home_iff.mpr ⟨hz,hm⟩)⟩
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hm
      exact ⟨⟨j,by change j<(holes n).length+_; omega⟩,by simp [rk,rowKey,hj,eq]⟩
    · let i := (holes n).length+(z-width n)
      have hi : i<boardSize A := by change i<(holes n).length+timeCount A*stride n; dsimp [i]; omega
      refine ⟨⟨i,hi⟩,?_⟩
      change rowKey (width n) (holes n) i=z
      unfold rowKey; split_ifs with hi <;> dsimp [i] at * <;> omega

lemma ck_image (z : ℕ) :
    (∃ c, ck A c=z) ↔ z<timeCount A*stride n+width n ∧
      ¬ (timeCount A*stride n ≤ z ∧ z-timeCount A*stride n∈home n n) := by
  let cap := timeCount A*stride n
  change _ ↔ z<cap+width n ∧ ¬(cap≤z ∧ z-cap∈home n n)
  constructor
  · rintro ⟨c,rfl⟩
    change (if c.val<cap then _ else _) < _ ∧ _
    by_cases h : c.val<cap
    · have he : ck A c=c.val := if_pos h
      rw [if_pos h,he]; omega
    · have hi : c.val-cap<(holes n).length := by have := c.isLt; change _<(holes n).length+cap at this; omega
      have hm := hole_mem.mp (List.getElem_mem (l:=holes n) hi)
      have he : ck A c=cap+(holes n)[c.val-cap] := by
        change (if c.val<cap then c.val else cap+(holes n)[c.val-cap]?.getD 0)=_; simp only [if_neg h,List.getElem?_eq_getElem hi,Option.getD_some]
      change ck A c<_ ∧ _
      rw [he]; simp [home_iff,hm.2,hm.1]
  · rintro ⟨bound,terminal⟩
    by_cases hz : z<cap
    · exact ⟨⟨z,by change z<(holes n).length+cap; omega⟩,if_pos hz⟩
    · have hm : z-cap∈holes n := hole_mem.mpr ⟨by omega,fun hm => terminal ⟨by omega,home_iff.mpr ⟨by change _<width n; omega,hm⟩⟩⟩
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hm
      let v := cap+j
      refine ⟨⟨v,by change v<(holes n).length+cap; dsimp [v]; omega⟩,?_⟩
      change (if v<cap then v else cap+(holes n)[v-cap]?.getD 0)=z
      simp [v,hj,eq]; omega

theorem first_cut (F : Flow A) (t : Fin (timeCount A)) (ht : t.val=0) : ins A F t = home n n := by
  ext j
  rw [ins_mem]
  constructor
  · rintro ⟨hj,h⟩
    by_contra nh
    obtain ⟨r,eq⟩ := (rk_image A j).mpr ⟨by have := positive_time A; have p := Nat.mul_pos this (Nat.zero_lt_succ (width n)); change _<timeCount A*stride n+width n; omega,nh⟩
    have key : ck A (ci A t ⟨j,hj⟩)=j := by simp [ck_ci,ht]
    have hm := (common_active A F r _ (eq.trans key.symm)).mpr h
    obtain ⟨u,i,_,hr,_⟩ := row_decode A F ⟨r,hm⟩
    have eqr := congrArg (rk A) hr
    change rk A r=_ at eqr; rw [eq,rk_ri,Nat.succ_mul] at eqr
    change j< n*n at hj; unfold stride at eqr; omega
  · intro hj; have h := (home_iff.mp hj).1; refine ⟨h,?_⟩
    by_contra no
    have key : ck A (ci A t ⟨j,h⟩)=j := by simp [ck_ci,ht]
    have hc := mem_image_of_mem (ck A) (mem_compl.mpr no)
    rw [key,←F.wireBalance] at hc
    obtain ⟨r,_,eq⟩ := mem_image.mp hc
    exact ((rk_image A j).mp ⟨r,eq⟩).2 hj

theorem last_cut (F : Flow A) (t : Fin (timeCount A)) (ht : t.val+1=timeCount A) :
    outs A F t = home n n := by
  ext j; rw [outs_mem]
  let cap := timeCount A*stride n
  have kr (hj : j<width n) : rk A (ri A t ⟨j,hj⟩)=cap+j := by simp [rk_ri,ht,cap]
  constructor
  · rintro ⟨hj,h⟩; by_contra no
    have hx : ∃ c, ck A c=cap+j := (ck_image A _).mpr (by change cap+j<cap+width n ∧ ¬(cap≤cap+j ∧ cap+j-cap∈home n n); simp [hj,no])
    obtain ⟨c,eq⟩ := hx
    have hc := (common_active A F _ c ((kr hj).trans eq.symm)).mp h
    let r := F.matching.symm ⟨c,hc⟩
    obtain ⟨u,_,i,_,he⟩ := row_decode A F r
    have h2 : c=ci A u i := by simpa [r] using he
    rw [h2,ck_ci] at eq
    have lt := block_lt u.isLt (Nat.lt_succ_of_lt i.isLt)
    change u.val*stride n+i.val<cap at lt; omega
  · intro hj; have h := (home_iff.mp hj).1; refine ⟨h,?_⟩
    by_contra no
    have hc := mem_image_of_mem (rk A) (mem_compl.mpr no)
    rw [kr h,F.wireBalance] at hc
    obtain ⟨c,_,eq⟩ := mem_image.mp hc
    apply ((ck_image A _).mp ⟨c,eq⟩).2
    change cap≤cap+j ∧ cap+j-cap∈home n n; simpa using hj
end
end Av321Compiler
