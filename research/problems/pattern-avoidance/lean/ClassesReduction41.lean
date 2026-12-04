import ClassesInverse41
import ClassesHeightPlan41
import ClassesTile41
namespace PermanentMod.Frame41
open Equiv Event40
noncomputable section
open scoped Classical

inductive Reached : {k : ℕ} → Perm (Fin k) → Prop
  | triple : Reached dec3
  | pairs : Reached pair4
  | window {k} {τ : Perm (Fin k)} : Occ dec3 τ → Window.Fits τ → Reached τ
  | spiral {k} {τ : Perm (Fin k)} {η : Perm (Fin 4)} :
      Classes39.Spiral.forbidden (fun i => (η i).val) → Occ η τ → Window.SpiralFits τ → Reached τ
  | tiles {k} {τ : Perm (Fin k)} : Tile.Stable τ → Tile.Fits τ → Reached τ
  | tall {k} {τ : Perm (Fin k)} : HasDescent τ 4 → Reached τ
  | transpose {k} {τ : Perm (Fin k)} : Reached τ → Reached τ.symm
  | reflect {k} {τ : Perm (Fin k)} : Reached τ → Reached (flip τ)
  | enclose {k f} {τ : Perm (Fin k)} (F : Frame f) : Reached τ → Reached (F.fill τ)

theorem Reached.length {k} {τ : Perm (Fin k)} (h : Reached τ) : 3≤k := by
  induction h with
  | triple => decide
  | pairs => decide
  | window oc _ =>
    obtain ⟨u,hu,_⟩ := oc; simpa using Fintype.card_le_of_injective u hu.injective
  | spiral _ oc _ =>
    obtain ⟨u,mu,_⟩ := oc; have z := Fintype.card_le_of_injective u mu.injective; simp at z; omega
  | tiles st _ =>
    obtain ⟨a,b,c,ab,bc,_⟩ := st; have z := c.isLt; change a.val < b.val at ab; change b.val<c.val at bc; omega
  | tall hd =>
    obtain ⟨u,mu,_⟩ := hd; have z := Fintype.card_le_of_injective u mu.injective; simp at z; omega
  | transpose _ ih => exact ih
  | reflect _ ih => exact ih
  | enclose _ _ ih => omega

theorem Reached.of_long {k : ℕ} (τ : Perm (Fin k)) (hk : 9 < k) : Reached τ := by
  rcases four_or_reverse τ hk with a|b
  · exact .tall a
  · have eq : flip (flip τ)=τ := by ext i; simp [flip]
    exact eq ▸ Reached.reflect (Reached.tall b)

def budget (v e : ℕ) := 4*(v*(8*((2*v+e)*(e+1))+7)+8*((2*v+e)*(e+1))+4)+4

private theorem signed_reduction {k} {τ : Perm (Fin k)} (h : Reached τ)
    {X : Type*} [LinearOrder X] {v e} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (s : ℤˣ), n≤(2*k+1)*budget v e+k ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A=(d.count:ℤ) ∧ detAvoid (Avoid τ) A=(s:ℤ)*d.count := by
  have sz := d.dimension
  have stretched := stretch_size d.compressed.schedule
  have dim : d.compressed.schedule.N+2≤budget v e := by unfold budget; omega
  have ds : (stretch d.compressed.schedule).size ≤ budget v e := by unfold budget; omega
  have scale (a : ℕ) : budget v e ≤ (2*a+1)*budget v e := by
    rw [Nat.add_mul,one_mul]; omega
  induction h with
  | triple =>
    have bound := scale 3
    obtain ⟨bin,rows,cols,per,det⟩ := d.reduction321
    have eq : (Avoid dec3 (n:=d.compressed.schedule.N))=Order38.free321 := funext fun p => propext (seed321 p)
    refine ⟨_,_,1,by omega,⟨bin,rows,cols⟩,?_,?_⟩
    · rw [eq]; exact per
    · rw [eq]; simpa only [Units.val_one,one_mul] using det
  | pairs =>
    have bound := scale 4
    obtain ⟨sp,per,det⟩ := d.reduction2143
    have sz := d.compressed.schedule.size2143
    have eq : (Avoid pair4 (n:=d.compressed.schedule.nTw+2))=Schedule.avoids2143 := funext fun p => propext (seed2143 p)
    refine ⟨_,_,1,by omega,sp,?_,?_⟩
    · rw [eq]; exact per
    · rw [eq]; simpa using det
  | @window a pat oc fits =>
    have bound := scale a
    obtain ⟨sp,p,q⟩ := Window.reduction oc fits (stretch d.compressed.schedule) (stretch_buffered _)
    have eq : (stretch d.compressed.schedule).count=d.count := (stretch_count _).trans (d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))))
    have sz2 : (stretch d.compressed.schedule).N≤budget v e := by
      have h := stretch_size d.compressed.schedule
      unfold Schedule.N at *; unfold budget; omega
    exact ⟨_,_,1,by omega,sp,p.trans (by rw [eq]),q.trans (by simp [eq])⟩
  | @spiral a pat eta no oc fits =>
    obtain ⟨A,sg,sp,p,q⟩ := Window.spiral_window no oc fits (stretch d.compressed.schedule) (stretch_buffered _)
    have eq : (stretch d.compressed.schedule).count=d.count := (stretch_count _).trans (d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))))
    have sz2 := (stretch d.compressed.schedule).size2143
    have bound := scale a
    have sz3 := stretch_size d.compressed.schedule
    unfold Schedule.N at sz2 sz3; unfold budget at *; exact ⟨_,A,sg,by omega,sp,p.trans (by rw [eq]),q.trans (by rw [eq])⟩
  | @tiles a pat st fit =>
    obtain ⟨A,sg,sp,p,q⟩ := Tile.reduction (stretch d.compressed.schedule) st fit (stretch_buffered _)
    have eq : (stretch d.compressed.schedule).count=d.count := (stretch_count _).trans (d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))))
    obtain ⟨i,j,l,ij,jl,_⟩ := st
    have hi := l.isLt; change i.val<j.val at ij; change j.val<l.val at jl
    have bound := Nat.mul_le_mul_right (budget v e) (show 3≤2*a+1 by omega)
    have small := Nat.mul_le_mul_left 3 ds
    exact ⟨_,A,sg,by rw [Nat.mul_comm]; omega,sp,p.trans (by rw [eq]),q.trans (by rw [eq])⟩
  | @tall a pat hd =>
    obtain ⟨P⟩ := plan_of_four pat hd
    obtain ⟨A,sg,sp,p,q⟩ := Lanes.height_reduction (stretch d.compressed.schedule) pat (stretch_buffered _) P
    have eq : (stretch d.compressed.schedule).count=d.count := (stretch_count _).trans (d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))))
    have bound := Nat.mul_le_mul_left (2*a+1) ds
    refine ⟨_,A,sg,?_,sp,p.trans (by rw [eq]),q.trans (by rw [eq])⟩
    simpa only [Lanes.size,Lanes.Cell,Lanes.Lane,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm (Fintype.card _)] using
      (show (2*a+1)*(stretch d.compressed.schedule).size ≤ (2*a+1)*budget v e+a by omega)
  | transpose _ ih =>
    obtain ⟨n,A,s,b,sp,p,q⟩ := ih
    obtain ⟨t,u⟩ := transpose_transfer _ A
    exact ⟨n,A.transpose,s,b,transpose_sparse A sp,t.trans p,u.trans q⟩
  | reflect _ ih =>
    obtain ⟨n,A,s,b,sp,per,det⟩ := ih
    obtain ⟨p,q⟩ := reflect_transfer _ A
    exact ⟨n,reflect A,(Fin.revPerm (n:=n)).sign*s,b,reflect_sparse A sp,p.trans per,by rw [q,det,←mul_assoc]; rfl⟩
  | @enclose a f pat F _ ih =>
    obtain ⟨n,A,s,b,sp,per,det⟩ := ih
    obtain ⟨p,q⟩ := F.transfer A (Avoid pat) (Avoid (F.fill pat)) (fun p => not_congr (F.occ_iff pat p))
    have mul := Nat.mul_le_mul_right (budget v e) (show 2*a+1≤2*(a+f)+1 by omega)
    exact ⟨_,F.board A,(F.fill (1:Perm (Fin n))).sign*s,by omega,F.sparse A sp,p.trans per,by rw [q,det,←mul_assoc]; rfl⟩

/-- A uniform sparse binary board simultaneously represents the unsigned and
signed restricted sums. Only the two final sign positions are charged. -/
theorem reduction {k : ℕ} {τ : Perm (Fin k)} (h : Reached τ)
    {X : Type*} [LinearOrder X] {v e : ℕ} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), n ≤ (2*k+1)*budget v e + k + 2 ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A = (d.count : ℤ) ∧ detAvoid (Avoid τ) A = (d.count : ℤ) := by
  obtain ⟨n,A,s,b,sp,per,det⟩ := signed_reduction h d
  have hk := h.length
  let asc := decide (τ ⟨k-1,by omega⟩<τ ⟨0,by omega⟩)
  obtain ⟨tail,sg⟩ := guard_choose (n:=n) asc s
  let F := guardFrame asc tail
  obtain ⟨p,q⟩ := F.transfer A (Avoid τ) (Avoid τ) (fun p => not_congr (guard_safe τ hk p tail asc rfl))
  refine ⟨_,F.board A,by omega,F.sparse A sp,p.trans per,?_⟩
  change (F.fill (1:Perm (Fin n))).sign=s at sg
  rw [q,sg,det]; rcases Int.units_eq_one_or s with eq|eq <;> simp [eq]

#print axioms reduction
end
end PermanentMod.Frame41
