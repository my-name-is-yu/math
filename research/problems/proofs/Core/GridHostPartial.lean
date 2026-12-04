import Core.GridHostComponents
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b : ℕ} {M : Fin a → Fin b → Option Bool}

def Trace.PinsCycle (T : Trace M) (C : Cycle M) := (∀ i s,T.f (C.rows i) s=C.rows i) ∧
  (∀ i s,T.g (C.cols i) s=C.cols i)

def cycleRule (C : Cycle M) (t : ℕ) : LockRule a b t :=
  fun X Y u v => (∀ i,Brackets X u (C.rows i)) ∧ (∀ j,Brackets Y v (C.cols j))

def cycleMarking (C : Cycle M) (H : OccupiedBands M) (lock : ∀ t : Trace M,t.PinsCycle C) :
    Marking M (size M (reps a b)) (cycleRule C _) where
  X := (rowSide M).slots
  Y := (colSide M).slots
  mark := mark M _
  valid := valid M
  align := aligned M
  lock := by
    intro x y h
    obtain ⟨l,cx,cy⟩ := clean h.1 h.2.1 (by unfold reps;omega)
    obtain ⟨r,c⟩:=lock (trace H h cx cy)
    constructor
    · intro j
      let i := C.rows j
      let w (b : Bool) := point (H.row i) b l 0
      have bit (b : Bool) : (rowSide M).endBit (w b)=b := rfl
      have band (b : Bool) : (rowSide M).band (w b)=i := H.row_eq i
      have g (b : Bool) := gapAt (rowSide M) (w b)
      simp only [band,bit] at g
      exact ⟨⟨_,(g false).mpr rfl,r j false⟩,⟨_,le_of_not_gt (mt (g true).mp (by decide)),r j true⟩⟩
    · intro j
      let i := C.cols j
      let w (b : Bool) := revpoint (H.col i) b l 0
      have bit (b : Bool) : (colSide M).endBit (w b)=b := by simp [colSide,w,revpoint]
      have band (b : Bool) : (colSide M).band (w b)=i := H.col_eq i
      have g (b : Bool) := gapAt (colSide M) (w b)
      simp only [band,bit] at g
      exact ⟨⟨_,(g false).mpr rfl,c j false⟩,⟨_,le_of_not_gt (mt (g true).mp (by decide)),c j true⟩⟩

theorem cycle_trace_target (C : Cycle M) (H : OccupiedBands M)
    (h : ∀ t : Trace M,t.PinsCycle C) (n : ℕ) : BoardTarget.{u} M n := by
  have card : Fintype.card (Cell M)≤a*b := by
    simpa using Fintype.card_le_of_injective (Subtype.val : Cell M → Fin a × Fin b) Subtype.val_injective
  refine ⟨_,Nat.add_le_add (base_size (inputVars n)) ?_,literalOn C (cycleMarking C H h) n (positive C) (fun _ _ z=>z)⟩
  rw [card_marks];calc
    _ ≤ (a*b)*4*(a+b+1) := by gcongr
    _ = _ := by ring

/-- Restrict a trace to an invariant connected subgrid. Extra components can fold and even disappear. -/
theorem fixed_subgrid {u v : ℕ} (r : Fin u ↪o Fin a) (c : Fin v ↪o Fin b)
    (conn : Connected (incidence (fun i j => M (r i) (c j)))) (T : Trace M)
    (hr : ∀ i s,∃ j,r j=T.f (r i) s) (hc : ∀ i s,∃ j,c j=T.g (c i) s) :
    (∀ i s,T.f (r i) s=r i) ∧ (∀ j s,T.g (c j) s=c j) := by
  let S := fun i j => M (r i) (c j)
  choose f fx using hr
  choose g gx using hc
  let push (e : Cell S) : Cell M := ⟨(r e.val.1,c e.val.2),e.property⟩
  let U : Trace S := {
    f:=f, g:=g
    rowOrd := fun h s w => r.le_iff_le.mp (by rw [fx,fx];exact T.rowOrd (r.strictMono h) s w)
    colOrd := fun h s w => c.le_iff_le.mp (by rw [gx,gx];exact T.colOrd (c.strictMono h) s w)
    edge := by intro e s;change M (r (f _ _)) (c (g _ _))=_;rw [fx,gx];exact T.edge (push e) s
    diffCol := by
      intro e d he hd s h
      apply T.diffCol (push e) (push d) (congrArg r he) (c.injective.ne hd) s
      exact (gx ..).symm.trans ((congrArg c h).trans (gx ..))
    diffRow := by
      intro e d he hd s h
      apply T.diffRow (push e) (push d) (congrArg c he) (r.injective.ne hd) s
      exact (fx ..).symm.trans ((congrArg r h).trans (fx ..)) }
  obtain ⟨rows,cols⟩:=U.rigid_connected conn
  exact ⟨fun i s=>(fx i s).symm.trans (congrArg r (rows i s)),
         fun j s=>(gx j s).symm.trans (congrArg c (cols j s))⟩

end
end CyclicGrid.HostMarks
