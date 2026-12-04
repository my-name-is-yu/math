import Core.GridFrameInsert

namespace CyclicGrid.Pins.FiniteTest
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
variable {a b t : ℕ}

def label (u v i : ℕ) : Fin 3 := if i<u then 0 else if i<v then 1 else 2
def label2 (u i : ℕ) : Fin 2 := if i<u then 0 else 1

private theorem boundary_iff {a : ℕ} (f : Fin t → Fin a) (m : Monotone f) (z : Fin a) (i : Fin t) :
    i.val<boundary f z ↔ f i<z := by
  constructor
  · intro h;by_contra! le
    exact h.not_ge (Finset.min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩)))
  · intro h;apply (lt_min'_iff _ _).mpr
    intro x mem;rcases mem_insert.mp mem with rfl|mem
    · exact i.isLt
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
      have le := (mem_filter.mp hj).2
      exact lt_of_not_ge (fun eq => h.not_ge (le.trans (m eq)))

def cut (f : Fin t → Fin a) (z : Fin a) : Fin (t+1) :=
  ⟨boundary f z,Nat.lt_succ_of_le (min'_le _ _ (mem_insert_self ..))⟩
theorem encode3 (f : Fin t → Fin 3) (m : Monotone f) :
    ∀ i,f i=label (cut f 1).val (cut f 2).val i.val := by
  intro i;unfold label cut;simp only [boundary_iff f m]
  generalize f i=z;fin_cases z <;> decide
theorem encode2 (f : Fin t → Fin 2) (m : Monotone f) :
    ∀ i,f i=label2 (cut f 1).val i.val := by
  intro i;unfold label2 cut;simp only [boundary_iff f m]
  generalize f i=z;fin_cases z <;> decide

/-- Only test the first marker of each ordered pair against a second marker
if they land in the same cell. Singletons check occupancy as well. -/
def ok (M : Fin a → Fin b → Option Bool) (p : Fin t → Fin t) (x : Fin t → Fin a) (y : Fin t → Fin b) :=
  (List.finRange t).all fun i => (List.finRange t).all fun j =>
    if x i=x j ∧ y (p i)=y (p j) then
      match M (x i) (y (p i)) with
      | none => false
      | some s => decide (i<j) == false || (decide (p j<p i) == s)
    else true

theorem ok_of_fits (M : Fin a → Fin b → Option Bool) (p : PermN t) (x : Fin t → Fin a) (y : Fin t → Fin b)
    (h : Fits M p x y) : ok M p x y=true := by
  simp only [ok,List.all_eq_true,List.mem_finRange,forall_const]
  intro i j
  split
  · rename_i eq
    obtain ⟨s,cell,ord⟩ := h.2.2 i j eq.1 eq.2
    rw [cell];by_cases lt : i<j
    · have z := ord lt;cases s <;> simp_all <;> exact ord.le
    · simp [lt]
  · rfl

def pinnedPoint (gx : Fin a → ℕ) (f : Fin t → Fin a) :=
  (List.finRange a).all fun r =>
    ((List.finRange t).any fun i => decide (i.val<gx r ∧ f i=r)) &&
    ((List.finRange t).any fun j => decide (gx r ≤ j.val ∧ f j=r))
theorem locked (S : Slots a t) (f : Fin t → Fin a) (h : pinnedPoint S.gap f=true) : Locks S f := by
  simpa [pinnedPoint,Locks] using h

end
end CyclicGrid.Pins.FiniteTest
