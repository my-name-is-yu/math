import Core.GridHostTarget
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b : ℕ} {M : Fin a → Fin b → Option Bool}

/-- The test is finite and depends only on the signed grid, even for disconnected grids. -/
def Trace.Stays (T : Trace M) :=
  ∀ x : Vertex a b × Bool,Reach (Adj (incidence M)) x.1 (T.vmap x).1

theorem Trace.rigid_of_stays (T : Trace M) (stay : T.Stays) : T.Rigid := by
  have e:=count_two_of_moves (incidence_sym (M:=M)) _ T.preserves T.locally_injective stay
  exact ⟨CyclicGrid.Frame.pin_ends _ (fun i=>by simpa only [row_card] using e (.inl i)) (fun _ _ h=>T.rowOrd h),
    CyclicGrid.Frame.pin_ends _ (fun i=>by simpa only [col_card] using e (.inr i)) (fun _ _ h=>T.colOrd h)⟩

theorem Trace.stays_iff_rigid (T : Trace M) : T.Stays ↔ T.Rigid := by
  refine ⟨T.rigid_of_stays,?_⟩
  rintro ⟨r,c⟩ ⟨v|w,s⟩
  · change Reach _ (Sum.inl v) (.inl (T.f v s));rw [r]
  · change Reach _ (Sum.inr w) (.inr (T.g w s));rw [c]

theorem component_target (C : Cycle M) (H : OccupiedBands M) (h : ∀ T : Trace M,T.Stays) (n : ℕ) :
    BoardTarget.{u} M n := target_of_rigid C H (fun T=>T.rigid_of_stays (h T)) n
end
end CyclicGrid.HostMarks
