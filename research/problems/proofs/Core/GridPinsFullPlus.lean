import Core.GridFrameFinite
namespace CyclicGrid.Examples.FullPlus
open Equiv Finset AvoidanceClasses GridCycleWalls Pins Pins.FiniteTest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def mask : Fin 2 → Fin 3 → Option Bool := ![![some false,some false,some false],![some false,some false,some false]]
def digit : Fin 12 → Fin 12 := ![0,4,8,11,7,3,1,5,9,10,6,2]
private theorem inj : ∀ i j,digit i=digit j → i=j := by decide
noncomputable def mark : PermN 12 := Equiv.ofBijective digit (Finite.injective_iff_bijective.mp fun i j => inj i j)
def bx : Fin 12 → Fin 2 := ![0,0,0,0,0,0,1,1,1,1,1,1]
def by' : Fin 12 → Fin 3 := ![0,0,0,0,1,1,1,1,2,2,2,2]
def gx : Fin 2 → ℕ := ![3,9]
def gy : Fin 3 → ℕ := ![2,6,10]
def X : Slots 2 12 := ⟨bx,by intro i j;exact (by decide : ∀ i j,i ≤ j → bx i ≤ bx j) i j,gx,
    by intro i j;exact (by decide : ∀ i j,i ≤ j → gx i ≤ gx j) i j,by decide,by decide⟩
def Y : Slots 3 12 := ⟨by',by intro i j;exact (by decide : ∀ i j,i ≤ j → by' i ≤ by' j) i j,gy,
    by intro i j;exact (by decide : ∀ i j,i ≤ j → gy i ≤ gy j) i j,by decide,by decide⟩
private theorem pass : ∀ r c d : Fin 13,
    let x := fun i : Fin 12 => label2 r.val i.val
    let y := fun i : Fin 12 => label c.val d.val i.val
    ok mask digit x y=true → pinnedPoint gx x=true ∧ pinnedPoint gy y=true := by
  intro r;fin_cases r <;> decide
noncomputable def frame : Frame mask 12 where
  X := X
  Y := Y
  mark := mark
  valid := ⟨X.mono,Y.mono,by
    change ∀ i j,bx i=bx j → by' (digit i)=by' (digit j) →
      ∃ s,mask (bx i) (by' (digit i))=some s ∧ (i<j → if s then digit j<digit i else digit i<digit j)
    decide⟩
  align := by decide
  lock := by
    intro u v h
    have ex := funext (encode2 u h.1)
    have ey := funext (encode3 v h.2.1)
    have z := ok_of_fits mask mark u v h
    change ok mask digit u v=true at z
    have e := pass (cut u 1) (cut v 1) (cut v 2) (by simpa only [←ex,←ey] using z)
    change Locks X u ∧ Locks Y v
    exact ⟨locked X _ (by simpa only [X,←ex] using e.1),locked Y _ (by simpa only [Y,←ey] using e.2)⟩
end CyclicGrid.Examples.FullPlus
