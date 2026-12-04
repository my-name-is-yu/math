import Core.Av321Wire
import Core.Av321Size
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {v : History A} (D : Trace A v)

lemma gate_allowed (z : Slot v) : board A (rout z) (cin D z) ≠ 0 := by
  obtain ⟨t,i⟩ := z
  rw [show board A (rout ⟨t,i⟩) (cin D ⟨t,i⟩) = _ from cell_entry A t _ _]
  let h := D.eqCard t
  let j := D.iso t i
  have eq : ord h j=i := (ord h).apply_symm_apply _
  intro zero
  apply D.ok t
  rw [minor,dif_pos h]
  apply prod_eq_zero (i:=j) (mem_univ _)
  rw [eq]; exact zero

def traceFlow : Flow A where
  rows := active (@rout R _ n A v)
  cols := active (cin D)
  matching := matcher D
  wireBalance := wire_balance D
  localKeys := by
    intro r; obtain ⟨⟨t,i⟩,rfl⟩ := (rr (v:=v)).surjective r
    rw [match_rr]; change rk A (ri A t _) ≠ ck A (ci A t _)
    rw [rk_ri,ck_ci]
    have hi := maskLt _ (D.iso t i).property
    change (t.val+1)*stride n+i.val≠t.val*stride n+(D.iso t i).val
    rw [Nat.succ_mul]; unfold stride width at *; omega
  allowed := by
    intro r; obtain ⟨z,rfl⟩ := (rr (v:=v)).surjective r
    rw [match_rr]; exact gate_allowed D z

theorem traceFlow_history : history A (traceFlow D)=v := by
  funext t; apply Subtype.ext; ext j
  change j∈outs A (traceFlow D) t ↔ j∈(v t).val
  rw [outs_mem]
  constructor
  · rintro ⟨hj,h⟩
    obtain ⟨⟨u,i⟩,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,he⟩ := ri_inj A eq
    have hjj : i.val=j := congrArg Fin.val he
    rw [←hjj]; exact i.property
  · intro hj; refine ⟨maskLt _ hj,?_⟩
    exact mem_image_of_mem (@rout R _ n A v) (mem_univ (⟨t,⟨j,hj⟩⟩ : Slot v))

/-- A single explicit polynomial-size transformation for each restricted sum.
The signed target uses a fixed checkerboard of edge signs above the diagonal. -/
theorem reduction (A : Matrix (Fin n) (Fin n) R) :
    A.permanent = perC (av _) (board A) ∧
    A.permanent = detC (av _) (twist (board A)) := by
  apply target_of_coverage
  intro v nz
  exact ⟨traceFlow (traceOf A v nz), traceFlow_history (traceOf A v nz)⟩
end
end Av321Compiler
