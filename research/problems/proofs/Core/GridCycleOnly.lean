import Core.GridFrameSandwich
namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
universe u
variable {a b : ℕ} {M : Fin a → Fin b → Option Bool}
/-- Every occupied cell is among the two incident cyclic edges. Entirely
empty ambient strips are allowed. -/
def Cycle.Only (C : Cycle M) := ∀ r c,(M r c).isSome →
  ∃ i,c=C.cols i ∧ (r=C.rows i ∨ r=C.rows (finRotate C.k i))

private theorem sort_embedding {k a : ℕ} (e : Fin k ↪ Fin a) :
    ∃ (f : Fin k ↪o Fin a) (p : Perm (Fin k)),∀ i,f (p i)=e i := by
  let s := univ.map e
  have sz : s.card=k := by simp [s]
  let iso := s.orderIsoOfFin sz
  let v (i : Fin k) : s := ⟨e i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  let p : Perm (Fin k) := Equiv.ofBijective (fun i => iso.symm (v i)) (Finite.injective_iff_bijective.mp
    (fun i j eq => e.injective (congrArg Subtype.val (iso.symm.injective eq))))
  exact ⟨s.orderEmbOfFin sz,p,fun i => congrArg Subtype.val (iso.apply_symm_apply (v i))⟩

/-- Usual free-grid semantics with a simple cycle of any length, every
edge direction allowed. No gridding, frame or certificate is assumed. -/
theorem only_cycle_target (C : Cycle M) (only : C.Only) (n : ℕ) : PolynomialTarget.{u} M n := by
  obtain ⟨r,rs,er⟩ := sort_embedding C.rows
  obtain ⟨c,cs,ec⟩ := sort_embedding C.cols
  let T i j := M (r i) (c j)
  let rot := finRotate C.k
  let f := rs.symm.trans cs
  let g := (rs.symm.trans rot.symm).trans cs
  let E (s : Bool) := if s then g else f
  have A (i) : E false (rs i)=cs i := by simp [E,f]
  have B (i) : E true (rs (rot i))=cs i := by simp [E,g]
  have fix (i) : rot i≠i := by
    letI : NeZero C.k := ⟨by have := C.two;omega⟩
    intro eq
    have h := congrArg Fin.val eq
    have one : (1:Fin C.k).val=1 := by
      change 1%C.k=1;exact Nat.mod_eq_of_lt C.two
    change (finRotate C.k i).val=i.val at h
    rw [finRotate_apply,Fin.val_add,one] at h
    have a:=i.isLt;have size:=C.two
    by_cases lt : i.val+1<C.k
    · rw [Nat.mod_eq_of_lt lt] at h;omega
    · have e : i.val+1=C.k := by omega
      rw [e,Nat.mod_self] at h;omega
  have sep (z) : E false z≠E true z := by
    obtain ⟨i,rfl⟩ := rs.surjective z
    have e:=B (rot.symm i);rw [Equiv.apply_symm_apply] at e
    rw [A,e];intro same
    have v := cs.injective same
    exact fix i ((congrArg rot v).trans (rot.apply_symm_apply i))
  have cells (u v) : (T u v).isSome ↔ ∃ d,E d u=v := by
    constructor
    · intro h;obtain ⟨i,col,row⟩ := only _ _ h
      have cv := c.injective (col.trans (ec i).symm)
      rcases row with h|h
      · have z:=r.injective (h.trans (er i).symm);exact ⟨false,by rw [z,A,cv]⟩
      · have z:=r.injective (h.trans (er (rot i)).symm);exact ⟨true,by rw [z,B,cv]⟩
    · rintro ⟨d,rfl⟩;obtain ⟨i,rfl⟩:=rs.surjective u;cases d
      · change (M (r (rs i)) (c (E false (rs i)))).isSome
        rw [A,ec,er];exact C.cell i
      · have e:=B (rot.symm i);rw [Equiv.apply_symm_apply] at e
        change (M (r (rs i)) (c (E true (rs i)))).isSome
        rw [e,ec,er];have z := C.nextCell (rot.symm i)
        change (M (C.rows (rot (rot.symm i))) (C.cols (rot.symm i))).isSome at z
        rwa [Equiv.apply_symm_apply] at z
  let P : Frame.Pure T := ⟨C.two,rs,cs,E,sep,A,B,cells⟩
  apply padded_pure_reduction P M r c (fun _ _ => rfl) _ n
  intro i j s h
  obtain ⟨u,col,row⟩ := only i j (by rw [h];rfl)
  refine ⟨?_,⟨cs u,(ec u).trans col.symm⟩⟩
  rcases row with h|h
  · exact ⟨rs u,(er u).trans h.symm⟩
  · exact ⟨rs (rot u),(er _).trans h.symm⟩
end
end CyclicGrid
