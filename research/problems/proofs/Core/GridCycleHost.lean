import Core.GridCycleOnly
import Core.GridFullTwoThree
namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
universe u
variable {a b : ℕ} {M : Fin a → Fin b → Option Bool}

/-- Erase all off-cycle cells without reordering either axis. This works for
a chosen cycle even when its induced submatrix has chords. -/
def Cycle.mask (C : Cycle M) (r : Fin a) (c : Fin b) : Option Bool :=
  if ∃ i,c=C.cols i ∧ (r=C.rows i ∨ r=C.rows (finRotate C.k i)) then M r c else none

theorem Cycle.from_mask (C : Cycle M) {r c s} (h : C.mask r c=some s) : M r c=some s := by
  unfold Cycle.mask at h;split at h <;> simp_all
def Cycle.in_mask (C : Cycle M) : Cycle C.mask where
  k := C.k
  two := C.two
  rows := C.rows
  cols := C.cols
  cell := fun i => by simpa [Cycle.mask,show ∃ z,C.cols i=C.cols z ∧ (C.rows i=C.rows z ∨ _) from ⟨i,rfl,Or.inl rfl⟩] using C.cell i
  nextCell := fun i => by
    simpa [Cycle.mask,show ∃ z,C.cols i=C.cols z ∧ (_ ∨ C.rows (finRotate C.k i)=C.rows (finRotate C.k z)) from ⟨i,rfl,Or.inr rfl⟩] using C.nextCell i

theorem Cycle.only_mask (C : Cycle M) : C.in_mask.Only := by
  intro r c h;change (C.mask r c).isSome at h
  unfold Cycle.mask at h;split at h
  · assumption
  · cases h

theorem Cycle.lower (C : Cycle M) (n : ℕ) : grid C.mask n ⊆ grid M n :=
  grid_inclusion ((OrderIso.refl _).toOrderEmbedding) ((OrderIso.refl _).toOrderEmbedding) (fun _ _ _ h => C.from_mask h)

theorem subcycle_reduction (C : Cycle M) (n : ℕ) : PolynomialTarget.{u} C.mask n :=
  only_cycle_target C.in_mask C.only_mask n

/-- For a general cyclic matrix only a physical layout for the particular
pure mask is still required. Host incidence outside the cycle is unrestricted. -/
theorem host_reduction (C : Cycle M) (n : ℕ)
    (layout : Certificate C.mask n ((a-1)+(b-1)+1)) : Target.{u} M n := by
  have ha:=Fintype.card_le_of_injective C.rows C.rows.injective
  have hb:=Fintype.card_le_of_injective C.cols C.cols.injective
  simp only [Fintype.card_fin] at ha hb
  have k:=C.two
  exact target_of_cycle_layout ((OrderIso.refl _).toOrderEmbedding) ((OrderIso.refl _).toOrderEmbedding)
    (fun _ _ _ h => C.from_mask h) (by omega) (by omega) layout

theorem transpose_grid (M : Fin a → Fin b → Option Bool) (n : ℕ) :
    grid (fun j i => M i j) n=(grid M n).map inverseMap := by
  ext p;constructor
  · intro h;obtain ⟨x,y,fit⟩ := (mem_filter.mp h).2
    refine mem_map.mpr ⟨p.symm,mem_filter.mpr ⟨mem_univ _,y,x,Frame.fits_inv fit⟩,?_⟩;rfl
  · intro h;obtain ⟨w,hw,rfl⟩ := mem_map.mp h;obtain ⟨x,y,fit⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,y,x,Frame.fits_inv fit⟩

theorem transpose_target {n : ℕ} (z : Target.{u} M n) : Target.{u} (fun j i => M i j) n := by
  obtain ⟨d,le,B,D,h⟩ := z
  refine ⟨d,(by simpa only [Nat.add_comm a b] using le),B.transpose,D.transpose,?_⟩
  intro R _ A;rw [transpose_grid]
  exact ⟨(transpose_per _ (B.map (Entry.eval A))).trans (h R A).1,
    (transpose_det _ (D.map (Entry.eval A))).trans (h R A).2⟩
/-- One uniform finite forbidden upper class for each signed pure cycle.
Its size depends only on the grid, and no geometric certificate is assumed. -/
theorem pure_sandwich {k : ℕ} {T : Fin k → Fin k → Option Bool} (P : Frame.Pure T) (n : ℕ) :
    let t := Frame.Count k (2*k+1)
    let d := Av321Compiler.boardSize (inputVars n)+t
    ∀ S : Finset (PermN d), grid T d ⊆ S → S ⊆ Pins.localUpper T t d →
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n), ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC S (B.map (Entry.eval A))=A.permanent ∧ detC S (D.map (Entry.eval A))=A.permanent := by
  have hk:=P.two
  exact Pins.literal_sandwich P.cycle P.frame n (by
    change 0<k*(8*(2*k+1))
    exact Nat.mul_pos (by omega) (by positivity))

end
end CyclicGrid
