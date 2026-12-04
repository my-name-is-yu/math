import Core.ForestRecognizer
import Mathlib.Order.PiLex
namespace ForestGreedy
open Finset Equiv
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
/-- A schedule orders the objects of a directed precedence relation. -/
def Sched (D : Fin n → Fin n → Prop) (s : P n) :=
  ∀ i j,D i j → s.symm i < s.symm j
def Violation (D : Fin n → Fin n → Prop) (s : P n) :=
  ∃ i j,i < j ∧ s j < s i ∧ ∀ k,i≤k → k < j → ¬D (s k) (s j)
def tm {n : ℕ} (i j k : Fin n) : Fin n :=
  if k=j then i else if h : i≤k ∧ k < j then ⟨k.val+1,by have:=j.isLt;change _ ∧ k.val < j.val at h;omega⟩ else k
theorem tm_val (i j k : Fin n) : (tm i j k).val=if k=j then i.val else if i≤k ∧ k < j then k.val+1 else k.val := by
  unfold tm;split_ifs <;> rfl
theorem tm_inj (i j : Fin n) (h:i < j) : Function.Injective (tm i j) := by
  intro k l eq;apply Fin.ext;have v:=congrArg Fin.val eq;rw [tm_val,tm_val] at v
  split_ifs at v <;> omega
noncomputable def move (i j : Fin n) (h:i < j) := Equiv.ofBijective (tm i j) ((Finite.injective_iff_bijective).mp (tm_inj i j h))

theorem optimal_iff (D : Fin n → Fin n → Prop) (s : P n) (ok : Sched D s) :
    (¬Violation D s) ↔ ∀ v : P n,Sched D v → ¬toLex (fun i=>v i) < toLex (fun i=>s i) := by
  constructor
  · intro no v sched ⟨i,pre,sm⟩
    change v i < s i at sm
    let j:=s.symm (v i)
    have same : s j=v i := s.apply_symm_apply _
    have lt : i < j := by
      rcases lt_trichotomy i j with h|h|h
      · exact h
      · have e: s i=v i := (congrArg s h).trans same;exact (lt_irrefl _ (e ▸ sm)).elim
      · have e:=pre j h;change v j=s j at e;have := v.injective (e.trans same);omega
    apply no
    refine ⟨i,j,lt,by simpa [same] using sm,?_⟩
    intro k lo hi dep
    have x:=sched _ _ dep
    rw [same,Equiv.symm_apply_apply] at x
    have z:=pre _ x
    change v (v.symm (s k))=s (v.symm (s k)) at z
    rw [Equiv.apply_symm_apply] at z
    have :=s.injective z; omega
  · rintro opt ⟨i,j,lt,sm,free⟩
    let f:=move i j lt
    let v:=f.symm.trans s
    have place (k) : f k=tm i j k := rfl
    have before (k : Fin n) (h : k < i) : f k=k := by rw [place];simp [tm,show k≠j from (h.trans lt).ne,h.not_ge]
    have atj : f j=i := by rw [place];simp [tm]
    apply opt v ?_ ⟨i,?_,?_⟩
    · intro x y dep
      obtain ⟨u,rfl⟩:=s.surjective x;obtain ⟨z,rfl⟩:=s.surjective y
      have uz : u < z := by simpa using ok _ _ dep
      change f (s.symm (s u)) < f (s.symm (s z))
      simp only [Equiv.symm_apply_apply,place,Fin.lt_def,tm_val]
      by_cases h:z=j
      · subst z;have ul : u < i := by by_contra! l;exact free u l uz dep
        simp [uz.ne,ul.not_ge];exact ul
      · split_ifs <;> omega
    · intro k h
      change s (f.symm k)=s k
      rw [(f.symm_apply_eq.mpr (before k h).symm)]
    · change s (f.symm i) < s i;rw [(f.symm_apply_eq.mpr atj.symm)];exact sm

theorem unique {D : Fin n → Fin n → Prop} {s v : P n} (hs : Sched D s) (hv : Sched D v)
    (ns : ¬Violation D s) (nv : ¬Violation D v) : s=v := by
  have a:=(optimal_iff D s hs).mp ns v hv
  have b:=(optimal_iff D v hv).mp nv s hs
  have e := le_antisymm (le_of_not_gt a) (le_of_not_gt b)
  exact Equiv.ext (congrFun (congrArg ofLex e))

theorem exists_canonical {D : Fin n → Fin n → Prop} (h : ∃ s,Sched D s) :
    ∃ s,Sched D s ∧ ¬Violation D s := by
  classical
  let S:=(univ.filter (Sched D)).image (fun s=>toLex (fun i=>s i))
  have ne : S.Nonempty := by obtain ⟨s,ok⟩:=h;exact ⟨_,mem_image.mpr ⟨s,by simp [ok],rfl⟩⟩
  obtain ⟨s,hs,e⟩:=mem_image.mp (min'_mem S ne)
  have ok:=(mem_filter.mp hs).2
  exact ⟨s,ok,(optimal_iff _ _ ok).mpr (fun v z=>by
    have l:=min'_le S _ (mem_image.mpr ⟨v,by simp [z],rfl⟩);rw [←e] at l;exact l.not_gt)⟩
end ForestGreedy
