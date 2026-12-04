import Core.GridFrameInsert
namespace CyclicGrid.Pins
open Equiv Finset AvoidanceClasses GridCycleWalls Layout
noncomputable section
open Classical
universe u
variable {a b n t : ℕ} {M : Fin a → Fin b → Option Bool}
def frameOrders (C : Cycle M) {L : LockRule a b t} (F : Marking M t L) {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Orders (Av321Compiler.boardSize A) where
  guards := t
  h := 0
  even := ⟨0,rfl⟩
  edges := []
  d := Av321Compiler.boardSize A+t
  rows := ((Axis.rank (C.row A)).sumCongr (Equiv.refl _)).trans (pos F.X (Axis.bands (C.row A)))
  cols := ((Axis.rank (C.col A)).sumCongr F.mark).trans (pos F.Y (Axis.bands (C.col A)))

theorem frame_send (C : Cycle M) {L : LockRule a b t} (F : Marking M t L) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (p : PermN (Av321Compiler.boardSize A)) :
    (frameOrders C F A).send p=pad F (Axis.bands (C.row A)) (Axis.bands (C.col A))
      (reindex (Axis.rank (C.row A)) (Axis.rank (C.col A)) p) := by
  let r := Axis.rank (C.row A)
  let c := Axis.rank (C.col A)
  let x := pos F.X (Axis.bands (C.row A))
  let y := pos F.Y (Axis.bands (C.col A))
  apply Equiv.ext;intro z
  change y ((c.sumCongr F.mark) ((p.sumCongr (Equiv.refl _)) (((r.sumCongr (Equiv.refl _)).symm) (x.symm z)))) =
    y (((c*p*r⁻¹).sumCongr F.mark) (x.symm z))
  cases x.symm z <;> rfl

theorem reductionOn (C : Cycle M) {L : LockRule a b t} (F : Marking M t L) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (use : ∀ u v,L F.X F.Y u v → (∀ i,Brackets F.X u (C.rows i)) ∧ (∀ j,Brackets F.Y v (C.cols j))) :
    let O := frameOrders C F A
    perC (grid M O.d) (O.moved (Av321Compiler.board A))=A.permanent ∧
    detC (grid M O.d) (O.moved (twist (Av321Compiler.board A)))=((O.phase:ℤ):R)*A.permanent := by
  let O := frameOrders C F A
  let B := Av321Compiler.board A
  let S := Av321Compiler.av (Av321Compiler.boardSize A)
  let D := grid M O.d
  have mem (p) (nz : ∀ i,B i (p i)≠0) : O.send p∈D ↔ p∈S := by
    change (frameOrders C F A).send p∈grid M _ ↔ _
    rw [frame_send,←C.support_iff A p nz]
    refine ⟨forceOn F _ _ (Axis.mono _) (Axis.mono _) ?_ _,accept F _ _ _⟩
    intro x y z
    exact ⟨fun _=>(use x y z).1 _,fun _=>(use x y z).2 _⟩
  have supp (i j) : twist B i j≠0 → B i j≠0 := by
    intro nz e;apply nz;change (-1:R)^_ * B i j=0;rw [e,mul_zero]
  obtain ⟨pr,dr⟩ := Av321Compiler.reduction A
  constructor
  · exact (by simpa [perC] using O.sum_of_membership D mem B (fun _ _ => id) (fun _ => (1:R)) : perC D (O.moved B)=perC S B) |>.trans pr.symm
  · change (∑ p∈D,((p.sign:ℤ):R)*weight (O.moved (twist B)) p)=_
    rw [O.sum_of_membership D mem (twist B) supp (fun p => ((p.sign:ℤ):R)),dr]
    unfold detC;rw [mul_sum];apply sum_congr rfl;intro p _
    rw [O.term_sign];simp [PosetDet.term,weight,mul_assoc,O,B]

theorem frame_reduction (C : Cycle M) (F : Frame M t) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    let O := frameOrders C F A
    perC (grid M O.d) (O.moved (Av321Compiler.board A))=A.permanent ∧
    detC (grid M O.d) (O.moved (twist (Av321Compiler.board A)))=((O.phase:ℤ):R)*A.permanent :=
  reductionOn C F A (fun _ _ z => ⟨fun i=>z.1 _,fun i=>z.2 _⟩)

/-- Literal projections with exactly the base order plus the marker count. -/
theorem literalOn (C : Cycle M) {L : LockRule a b t} (F : Marking M t L) (n : ℕ) (pos : 0<t)
    (use : ∀ u v,L F.X F.Y u v → (∀ i,Brackets F.X u (C.rows i)) ∧ (∀ j,Brackets F.Y v (C.cols j))) :
    let d := Av321Compiler.boardSize (inputVars n)+t
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n), ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧ detC (grid M d) (D.map (Entry.eval A))=A.permanent := by
  let X := inputVars n
  let O := frameOrders C F X
  let B := Av321Compiler.board X
  let i₀ : Fin O.d := ⟨0,by change 0<Av321Compiler.boardSize X+t;omega⟩
  obtain ⟨v,w⟩ := reductionOn C F X use
  let D := SquareCompiler.normalize ((O.phase:ℤ):Poly n) i₀ (O.moved (twist B))
  have ed : detC (grid M O.d) D=X.permanent := by
    rw [SquareCompiler.normalized_det,w]
    rcases Int.units_eq_one_or O.phase with h|h <;> simp [h,O] at *
  exact project _ _ D (O.moved_lit B (base_lit n))
    (normalize_lit _ _ _ (O.moved_lit _ (twist_lit B (base_lit n)))) v ed

theorem literal_frame (C : Cycle M) (F : Frame M t) (n : ℕ) (pos : 0<t) :
    let d := Av321Compiler.boardSize (inputVars n)+t
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n), ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧ detC (grid M d) (D.map (Entry.eval A))=A.permanent :=
  literalOn C F n pos (fun _ _ z=>⟨fun i=>z.1 _,fun i=>z.2 _⟩)

theorem target_of_frame (C : Cycle M) (F : Frame M t) (n : ℕ) (pos : 0<t)
    (size : Av321Compiler.boardSize (inputVars n)+t≤5000*(a+b+1)*(n+1)^14) : Target.{u} M n := by
  exact ⟨_,size,literal_frame C F n pos⟩
end
end CyclicGrid.Pins
