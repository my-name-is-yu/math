import ClassesGeometry42
namespace PermanentMod.Cycle42.Geo
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

theorem rank_before (T : Template) (r : Bool) {p q : Slot s}
    (lt : raw s T r p<raw s T r q) : rank s T r p<rank s T r q := by
  unfold rank
  apply (sorted _ _).property _ _ |>.mpr
  let n := Fintype.card (Slot s)
  have b := ((Fintype.equivFin _ : Slot s ≃ _) p).isLt
  have h := Nat.mul_le_mul_right n (show raw s T r p+1≤raw s T r q from lt)
  rw [Nat.add_mul,one_mul] at h; change _+_ < _+_; unfold n at h; omega

theorem group_bd (T : Template) (ax : ℕ) (w : Fin v) {d : ℕ} (hd : d<16) :
    groupKey s T ax w d<16*(v+1) := by
  unfold groupKey; split <;> try split
  all_goals first | (have := w.isLt; omega) | skip
  rename_i p a b ev
  unfold wireKey grp Cycle42.digit
  split_ifs <;> first | (have := a.isLt; have := w.isLt; omega) |
    (have := (T.key (decide (4≤ax%8)) (Fin.ofNat' 15 ((if w.val=a.val then 0 else 6)+d))).isLt; split_ifs at this <;> have := a.isLt <;> have := w.isLt <;> omega)

theorem port_bd {A H ax l : ℕ} (b : Bool) (hl : l<3) : Walk.port A H ax l b<16 := by
  cases b <;> unfold Walk.port <;> split_ifs <;> (try simp) <;> omega

theorem inner_bd (T x r) (p : Slot s) : inner s T x r p<16*(v+1) := by
  rcases p with ⟨w,h⟩|⟨j,b,l⟩
  · apply group_bd; apply port_bd
    exact (Walk.bounds (A:=start s w) (by have := h.isLt; omega : h.val≤6*half s w) (half_pos s w) (x w)).2.2
  · dsimp [inner,pinKey]
    have small := (T.key b ⟨12+l.val,by have := l.isLt; omega⟩).isLt
    split <;> first | omega | (rename_i a b ev; have := a.isLt; omega)

theorem side_before (T x r) {p q : Slot s} (h : axis r (arc s x p)<axis r (arc s x q)) :
    rank s T r (atSide s x r p)<rank s T r (atSide s x r q) := by
  apply rank_before; rw [raw_side,raw_side]
  have b := inner_bd s T x r p
  have hh := Nat.mul_le_mul_right (16*(v+1)) (show axis r (arc s x p)+1 ≤ axis r (arc s x q) from h)
  rw [Nat.add_mul,one_mul] at hh; omega

theorem side_same (T x r) {p q : Slot s} (ax : axis r (arc s x p)=axis r (arc s x q))
    (h : inner s T x r p < inner s T x r q) :
    rank s T r (atSide s x r p)<rank s T r (atSide s x r q) := by
  apply rank_before; rw [raw_side,raw_side,ax]; omega

def eventCell (t : ℕ) := t%8=2 ∨ t%8=4
def testAxis (a : ℕ) := 2≤a%8 ∧ a%8≤5
theorem axis_event {t : ℕ} (h : eventCell t) (r : Bool) :
    testAxis (axis r t) ∧ (axis r t)/8=t/8 ∧ (4≤(axis r t)%8 ↔ t%8=4) := by
  cases r <;> dsimp [axis,rowAxis,colAxis,testAxis,eventCell] at * <;> omega

theorem touching {t : ℕ} (r : Bool) (on : testAxis (axis r t)) :
    (axis r t)/8=t/8 ∧ 1≤t%8 ∧ t%8≤5 := by
  cases r <;> dsimp [axis,rowAxis,colAxis,testAxis] at * <;> omega

theorem uncap (w : Fin v) {ax : ℕ} (on : testAxis ax) (l : ℕ) (b : Bool) :
    Walk.port (start s w) (half s w) ax l b=2*l+b.toNat := by
  unfold Walk.port; rw [stop]
  dsimp [start,testAxis] at *; split_ifs <;> omega

theorem on_group (T : Template) {ax : ℕ} (on : testAxis ax) (w : Fin v) (p : ℕ) :
    groupKey s T ax w p= match s.edge (ax/8) with
      | none => 16*w.val+p
      | some (a,b) => wireKey T (decide (4≤ax%8)) a b w p := by
  unfold testAxis at on; unfold groupKey; rw [if_pos on]; cases e : s.edge (ax/8) with
  | none => rfl
  | some p => cases p; rfl

theorem wire_info (x : Fin v→Bool) (w : Fin v) (h : Fin (6*half s w+1)) :
    let a := Walk.trace (start s w) (half s w) h (x w)
    start s w≤a.t ∧ a.t≤8*(s.last w+1) ∧ a.lane<3 ∧
      a.rail=xor (x w) (decide (a.t%2=1)) ∧
      (a.t=8*(s.last w+1) → h.val=6*half s w) := by
  dsimp only
  have le : h.val≤6*half s w := by have := h.isLt; omega
  have bd := Walk.bounds (A:=start s w) le (half_pos s w) (x w)
  have ph := Walk.phase (A:=start s w) (by unfold start; omega) le (half_pos s w) (x w)
  have inv := Walk.inverse_trace (A:=start s w) le (half_pos s w) (x w)
  rw [stop] at bd inv
  exact ⟨bd.1,bd.2.1,bd.2.2,ph,fun hh => by simpa only [hh,if_pos rfl] using inv.symm⟩

theorem wire_unique (x : Fin v→Bool) (w : Fin v) {i j : Fin (6*half s w+1)}
    (ht : (Walk.trace (start s w) (half s w) i (x w)).t=(Walk.trace (start s w) (half s w) j (x w)).t)
    (hl : (Walk.trace (start s w) (half s w) i (x w)).lane=(Walk.trace (start s w) (half s w) j (x w)).lane) : i=j := by
  have ix (q : Fin (6*half s w+1)) := Walk.inverse_trace (A:=start s w)
    (by have := q.isLt; omega : q.val≤6*half s w) (half_pos s w) (x w)
  apply Fin.ext; rw [←ix i,←ix j,ht,hl,
    (wire_info s x w i).2.2.2.1, (wire_info s x w j).2.2.2.1,ht]
end
end PermanentMod.Cycle42.Geo
