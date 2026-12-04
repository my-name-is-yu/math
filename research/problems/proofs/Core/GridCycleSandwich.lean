import Core.GridCycleProjection
namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls Layout
noncomputable section
open Classical
universe u
namespace Layout.Orders
variable {n s : ℕ} (O : Orders s)

theorem moved_lit (B : Matrix (Fin s) (Fin s) (Poly n)) (lit : ∀ i j,B i j∈literals n) (i j) :
    O.moved B i j∈literals n := by
  have zero := zero_lit n
  have one := unit_lit n false
  change (1:Poly n)∈literals n at one
  have g (x y : Base s O.guards) : guard B x y∈literals n := by
    cases x <;> cases y <;> simp only [guard]
    all_goals first | apply lit | exact zero | split <;> assumption
  have single {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Poly n)) (i j : ι)
      (L : ∀ x y,A x y∈literals n) (h : ℕ) (x y : GridEdgeSplit.Idx ι h) :
      GridEdgeSplit.pathBoard A i j h x y∈literals n := by
    induction h with
    | zero => apply L
    | succ h ih =>
      cases x <;> cases y <;> simp only [GridEdgeSplit.pathBoard,GridEdgeSplit.board]
      all_goals try split
      all_goals first | apply ih | exact zero | exact one
  have all (es : Edges s O.guards) (x y : Paths.Vert (Base s O.guards) O.h es.length) :
      Paths.board O.h (guard B) es x y∈literals n := by
    induction es with
    | nil => exact g x y
    | cons e es ih => apply single _ _ _ ih
  exact all _ _ _

end Layout.Orders

/-- The only missing data on a chosen pure cycle are two physical orders,
one set of designated cuts, and the disjoint triples produced by a crossed
pair. Counts below are syntactic, independent of the coefficient ring. -/
structure Certificate {a b : ℕ} (M : Fin a → Fin b → Option Bool) (n q : ℕ) where
  O : Orders (Av321Compiler.boardSize (inputVars n))
  index : Fin O.d
  guards : O.guards≤2*Av321Compiler.boardSize (inputVars n)+2
  nodup : O.edges.Nodup
  short : O.h≤2*q+4
  geometry : O.Geometry M q (Av321Compiler.av _) (Av321Compiler.board (inputVars n))

/-- One pair of symbolic matrices works simultaneously for every sandwich
class at this dimension and every coefficient ring. -/
theorem project_sandwich {a b n q : ℕ} {M : Fin a → Fin b → Option Bool}
    (H : Certificate M n q) (C : Finset (PermN H.O.d))
    (lo : grid M H.O.d ⊆ C) (hi : C ⊆ upper q H.O.d) :
    ∃ P Q : Matrix (Fin H.O.d) (Fin H.O.d) (Entry n),
      ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        perC C (P.map (Entry.eval A))=A.permanent ∧ detC C (Q.map (Entry.eval A))=A.permanent := by
  let X := inputVars n
  let B := Av321Compiler.board X
  have support (i j) : twist B i j≠0 → B i j≠0 := by
    intro nz e;apply nz;change (-1:Poly n)^_ * B i j=0;rw [e,mul_zero]
  obtain ⟨v,w⟩ := H.O.sandwich H.geometry C lo hi (twist B) support
  obtain ⟨v',w'⟩ := Av321Compiler.reduction X
  have equal := w.trans (congrArg (fun t => ((H.O.phase:ℤ):Poly n)*t) w'.symm)
  let D := SquareCompiler.normalize ((H.O.phase:ℤ):Poly n) H.index (H.O.moved (twist B))
  have eqD : detC C D=X.permanent := by
    rw [SquareCompiler.normalized_det,equal]
    rcases Int.units_eq_one_or H.O.phase with hp|hp <;> simp [hp]
  apply project C (H.O.moved B) D (H.O.moved_lit B (base_lit n))
    (normalize_lit _ _ _ (H.O.moved_lit _ (twist_lit B (base_lit n)))) (v.trans v'.symm) eqD

/-- Pure-cycle certificates can be used in any host of the indicated size
and sign pattern. Extra occupied cells impose no further obligation. -/
theorem target_of_cycle_layout {a b a' b' n : ℕ} {M : Fin a → Fin b → Option Bool}
    {host : Fin a' → Fin b' → Option Bool}
    (r : Fin a ↪o Fin a') (c : Fin b ↪o Fin b')
    (keep : ∀ i j s,M i j=some s → host (r i) (c j)=some s)
    (ha : 0<a') (hb : 0<b')
    (H : Certificate M n ((a'-1)+(b'-1)+1)) : Target.{u} host n := by
  refine ⟨H.O.d,size_bound H.O H.guards H.nodup (by have := H.short;omega),?_⟩
  apply project_sandwich H _ (grid_inclusion r c keep)
  apply grid_subset_upper;omega

end
end CyclicGrid
