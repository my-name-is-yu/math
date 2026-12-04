import Core.GridFrameUpper
namespace CyclicGrid.Pins
open Equiv Finset AvoidanceClasses GridCycleWalls Layout
noncomputable section
open Classical
universe u
variable {a b n t : ℕ} {M : Fin a → Fin b → Option Bool}
theorem framed_reduction (C : Cycle M) (F : Frame M t) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    let O := frameOrders C F A
    ∀ D : Finset (PermN O.d), grid M O.d ⊆ D → D ⊆ localUpper M t O.d →
    perC D (O.moved (Av321Compiler.board A))=A.permanent ∧
    detC D (O.moved (twist (Av321Compiler.board A)))=((O.phase:ℤ):R)*A.permanent := by
  let O := frameOrders C F A
  let B := Av321Compiler.board A
  let S := Av321Compiler.av (Av321Compiler.boardSize A)
  dsimp only
  intro D lo hi
  have mem (p) (nz : ∀ i,B i (p i)≠0) : O.send p∈D ↔ p∈S := by
    change (frameOrders C F A).send p∈D ↔ _
    rw [frame_send]; exact (local_sandwich F _ _ (Axis.mono _) (Axis.mono _) _ D lo hi).trans (C.support_iff A p nz)
  have supp (i j) : twist B i j≠0 → B i j≠0 := by
    intro nz e;apply nz;change (-1:R)^_ * B i j=0;rw [e,mul_zero]
  obtain ⟨pr,dr⟩ := Av321Compiler.reduction A
  constructor
  · exact (by simpa [perC] using O.sum_of_membership D mem B (fun _ _ => id) (fun _ => (1:R)) : perC D (O.moved B)=perC S B) |>.trans pr.symm
  · change (∑ p∈D,((p.sign:ℤ):R)*weight (O.moved (twist B)) p)=_
    rw [O.sum_of_membership D mem (twist B) supp (fun p => ((p.sign:ℤ):R)),dr]
    unfold detC;rw [mul_sum];apply sum_congr rfl;intro p _
    rw [O.term_sign];simp [PosetDet.term,weight,mul_assoc,O,B]

theorem literal_sandwich (C : Cycle M) (F : Frame M t) (n : ℕ) (pos : 0<t) :
    let d := Av321Compiler.boardSize (inputVars n)+t
    ∀ S : Finset (PermN d), grid M d ⊆ S → S ⊆ localUpper M t d →
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n), ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC S (B.map (Entry.eval A))=A.permanent ∧ detC S (D.map (Entry.eval A))=A.permanent := by
  dsimp only
  intro S lo hi
  let X := inputVars n
  let O := frameOrders C F X
  let B := Av321Compiler.board X
  let i₀ : Fin O.d := ⟨0,by change 0<Av321Compiler.boardSize X+t;omega⟩
  obtain ⟨v,w⟩ := framed_reduction C F X S lo hi
  let D := SquareCompiler.normalize ((O.phase:ℤ):Poly n) i₀ (O.moved (twist B))
  have ed : detC S D=X.permanent := by
    exact (SquareCompiler.normalized_det (C:=S) (s:=((O.phase:ℤ):Poly n)) (i₀:=i₀) (B:=O.moved (twist B))).trans (by
      rw [w]
      rcases Int.units_eq_one_or O.phase with h|h <;> simp [h,O] at *)
  exact project _ _ D (O.moved_lit B (base_lit n))
    (normalize_lit _ _ _ (O.moved_lit _ (twist_lit B (base_lit n)))) v ed

end
end CyclicGrid.Pins
