import Core.GridHostConnected
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b q : ℕ} {M : Fin a → Fin b → Option Bool}
abbrev reps (a b : ℕ) := a+b+1

theorem gapAt {α : Type*} [Fintype α] (S : Side α a b q) (x : α) :
    (S.index x).val<S.slots.gap (S.band x) ↔ S.endBit x=false := by
  change _<S.gap _ ↔ _
  rw [S.gap_iff]
  cases e:S.endBit x <;> simp [level]

def frameOfCuts (H : OccupiedBands M)
    (lock : ∀ x y (h : Fits M (mark M (reps a b)) x y) l (cx : (rowSide M).Clean x l) (cy : (colSide M).Clean y l),
      (trace H h cx cy).Rigid) :
    Pins.Frame M (size M (reps a b)) where
  X := (rowSide M).slots
  Y := (colSide M).slots
  mark := mark M _
  valid := valid M
  align := aligned M
  lock := by
    intro x y h
    obtain ⟨l,cx,cy⟩ := clean h.1 h.2.1 (by unfold reps;omega)
    obtain ⟨r,c⟩:=lock x y h l cx cy
    constructor
    · intro i
      let w (b : Bool) := point (H.row i) b l 0
      have bit (b : Bool) : (rowSide M).endBit (w b)=b := rfl
      have band (b : Bool) : (rowSide M).band (w b)=i := H.row_eq i
      have g (b : Bool) := gapAt (rowSide M) (w b)
      simp only [band,bit] at g
      exact ⟨⟨_,(g false).mpr rfl,r i false⟩,⟨_,le_of_not_gt (mt (g true).mp (by decide)),r i true⟩⟩
    · intro i
      let w (b : Bool) := revpoint (H.col i) b l 0
      have bit (b : Bool) : (colSide M).endBit (w b)=b := by simp [colSide,w,revpoint]
      have band (b : Bool) : (colSide M).band (w b)=i := H.col_eq i
      have g (b : Bool) := gapAt (colSide M) (w b)
      simp only [band,bit] at g
      exact ⟨⟨_,(g false).mpr rfl,c i false⟩,⟨_,le_of_not_gt (mt (g true).mp (by decide)),c i true⟩⟩

def frame (H : OccupiedBands M) (lock : ∀ t : Trace M,t.Rigid) : Pins.Frame M (size M (reps a b)) :=
  frameOfCuts H (fun _ _ h _ cx cy=>lock (trace H h cx cy))

private theorem nonempty_row {r : Fin a} {c : Fin b}
    (p : Reach (Adj (incidence M)) (Sum.inl r) (.inr c)) :
    ∃ j,(M r j).isSome := by
  rcases Relation.ReflTransGen.cases_head p with eq|⟨z,h,_⟩
  · cases eq
  · cases z with
    | inl i => cases h
    | inr j => exact ⟨j,h⟩
private theorem nonempty_col {r : Fin a} {c : Fin b}
    (p : Reach (Adj (incidence M)) (Sum.inr c) (.inl r)) :
    ∃ i,(M i c).isSome := by
  rcases Relation.ReflTransGen.cases_head p with eq|⟨z,h,_⟩
  · cases eq
  · cases z with
    | inr j => cases h
    | inl i => exact ⟨i,h⟩
def bandsOfConnected (C : Cycle M) (h : Connected (incidence M)) : OccupiedBands M := by
  let i : Fin C.k := ⟨0,by have := C.two;omega⟩
  have hr (r : Fin a) := nonempty_row (h (.inl r) (.inr (C.cols i)))
  have hc (c : Fin b) := nonempty_col (h (.inr c) (.inl (C.rows i)))
  choose r hh using hr
  choose c kk using hc
  exact ⟨fun i=>⟨(i,r i),hh i⟩,fun j=>⟨(c j,j),kk j⟩,fun _=>rfl,fun _=>rfl⟩

theorem card_marks (M : Fin a → Fin b → Option Bool) (q : ℕ) :
    size M q=Fintype.card (Cell M)*4*q := by simp [size,Mark];ring
theorem positive (C : Cycle M) : 0<size M (reps a b) := by
  let i : Fin C.k := ⟨0,by have := C.two;omega⟩
  have inst : Nonempty (Cell M) := ⟨⟨(C.rows i,C.cols i),C.cell i⟩⟩
  rw [card_marks];have := Fintype.card_pos_iff.mpr inst
  exact Nat.mul_pos (Nat.mul_pos this (by decide)) (by unfold reps;omega)

def BoardTarget (M : Fin a → Fin b → Option Bool) (n : ℕ) : Prop :=
  ∃ d ≤ 15*(n+1)^7+4*a*b*(a+b+1), ∃ B D : Matrix (Fin d) (Fin d) (Entry n),
    ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧
      detC (grid M d) (D.map (Entry.eval A))=A.permanent

theorem target_of_rigid (C : Cycle M) (H : OccupiedBands M) (rig : ∀ t : Trace M,t.Rigid) (n : ℕ) :
    BoardTarget.{u} M n := by
  have card : Fintype.card (Cell M)≤a*b := by
    simpa using Fintype.card_le_of_injective (Subtype.val : Cell M → Fin a × Fin b) Subtype.val_injective
  refine ⟨_,Nat.add_le_add (base_size (inputVars n)) ?_,literal_frame C (frame H rig) n (positive C)⟩
  rw [card_marks];calc
    _ ≤ (a*b)*4*(a+b+1) := by gcongr
    _ = _ := by ring

/-- Both templates work for all inputs and coefficient rings. Off-cycle cells
have completely unrestricted signs and incidences within the connected host. -/
theorem connected_target (C : Cycle M) (h : Connected (incidence M)) (n : ℕ) :
    BoardTarget.{u} M n :=
  target_of_rigid C (bandsOfConnected C h) (fun T=>T.rigid_connected h) n

end
end CyclicGrid.HostMarks

namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b a' b' : ℕ} {M : Fin a → Fin b → Option Bool} {N : Fin a' → Fin b' → Option Bool}

/-- Empty bands may be inserted in arbitrary positions, including between two used bands. -/
theorem connected_padded_target (C : Cycle M) (h : Connected (incidence M))
    (r : Fin a ↪o Fin a') (c : Fin b ↪o Fin b')
    (keep : ∀ i j,N (r i) (c j)=M i j)
    (only : ∀ i j s,N i j=some s → (∃ u,r u=i) ∧ (∃ v,c v=j)) (n : ℕ) :
    BoardTarget.{u} N n := by
  obtain ⟨d,sz,B,D,ev⟩ := connected_target.{u} C h n
  have ra := Fintype.card_le_of_injective r r.injective
  have cb := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_fin] at ra cb
  refine ⟨d,sz.trans (by gcongr),B,D,?_⟩
  rw [trim r c keep only];exact ev

/-- A single finite avoidance ceiling works for every input size in a connected host. -/
theorem connected_sandwich (C : Cycle M) (h : Connected (incidence M)) (n : ℕ) :
    let t := size M (reps a b)
    let d := Av321Compiler.boardSize (inputVars n)+t
    ∀ S : Finset (PermN d), grid M d ⊆ S → S ⊆ localUpper M t d →
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n), ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC S (B.map (Entry.eval A))=A.permanent ∧ detC S (D.map (Entry.eval A))=A.permanent :=
  literal_sandwich C (frame (bandsOfConnected C h) (fun T=>T.rigid_connected h)) n (positive C)
end
end CyclicGrid.HostMarks
