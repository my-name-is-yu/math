import Core.GridFramePure
import Core.GridFrameMiddle
import Core.GridFrameReduction
namespace CyclicGrid.Frame.Pure
open Equiv Finset Pins GridCycleWalls AvoidanceClasses
noncomputable section
open Classical
variable {k q : ℕ} {M : Fin k → Fin k → Option Bool} (P : Pure M)

private theorem dist {E : Bool → Ends k ≃ Ends k} {p : PermN (Count k q)}
    {u v : Fin (Count k q) → Fin k} {T : Fin k → Fin k → Option Bool}
    (h : Fits T p u v) (i : Fin q)
    (one : Clean (blocks k q) u i) (two : Clean (blocks k q) v i)
    (maps : ∀ e l z,p (addr e l z)=addr (E (bit z) e) l z)
    (different : ∀ e,(E false e).1≠(E true e).1)
    (e : Ends k) : v (addr (E false e) i 0)≠v (addr (E true e) i 0) := by
  intro bad
  have dest (z : Fin 4) : v (p (addr e i z))=v (p (addr e i 0)) := by
    rw [maps,maps];change _=v (addr (E false e) i 0)
    have hz := two (E (bit z) e) z
    change v (addr _ i z)=v (addr _ i 0) at hz
    rw [hz];cases b : bit z
    · rfl
    · exact bad.symm
  apply apart h e i (one e) dest
  · rw [maps,maps,band_addr,band_addr];rfl
  · rw [maps,maps,band_addr,band_addr];exact different e

theorem locks (u v : Fin (Count k q) → Fin k) (h : Fits M (P.mark q) u v) (budget : 2*k<q) :
    Locks (slots k q) u ∧ Locks (slots k q) v := by
  obtain ⟨i,uc,vc⟩ := clean_block (blocks k q) (blocks k q) u v h.1 h.2.1 budget
  let f (e : Ends k) := u (addr e i 0)
  let g (e : Ends k) := v (addr e i 0)
  have ro (s t : Fin k) (lt : s<t) (x y : Bool) : f (s,x)≤f (t,y) :=
    h.1 ((strip_lt (e:=(s,x)) (f:=(t,y)) lt i i 0 0).le)
  have co (s t : Fin k) (lt : s<t) (x y : Bool) : g (s,x)≤g (t,y) :=
    h.2.1 ((strip_lt (e:=(s,x)) (f:=(t,y)) lt i i 0 0).le)
  have sr := dist h i uc vc P.forward (fun e => P.sep e.1)
  have sc := dist (E:=fun b => (P.liftEdge b).symm) (fits_inv h) i vc uc P.backward (fun e ne => by
    change (P.edge false).symm e.1=(P.edge true).symm e.1 at ne
    have eq := congrArg (P.edge true) ne
    rw [Equiv.apply_symm_apply] at eq
    exact P.sep ((P.edge false).symm e.1) (by simpa using eq.symm))
  have oc (b : Bool) (e : Ends k) : ∃ c,P.edge c (f e)=g (P.liftEdge b e) := by
    let z : Fin 4 := if b then 1 else 0
    have bz : bit z=b := by cases b <;> rfl
    have fit := h.2.2 (addr e i z) (addr e i z) rfl rfl
    obtain ⟨s,cell,_⟩ := fit
    rw [P.forward,bz] at cell
    have x := uc e z;have y := vc (P.liftEdge b e) z
    change u (addr e i z)=f e at x;change v (addr _ i z)=g _ at y
    rw [x,y] at cell
    apply (P.cells _ _).mp;rw [cell];rfl
  obtain ⟨rows,cols⟩ := rigid P.two P.rs P.cs P.edge P.edgeA P.edgeB P.liftEdge f g ro co sr sc oc
  have both (w : Fin (Count k q) → Fin k) (fix : ∀ r s,w (addr (r,s) i 0)=r) :
      Locks (slots k q) w := by
    intro r
    have lo:=before_gap (r,false) i 0;have hi:=before_gap (r,true) i 0
    simp only [Bool.not_false,Bool.not_true,decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at lo hi
    exact ⟨⟨_,lo,fix r false⟩,⟨_,hi,fix r true⟩⟩
  exact ⟨both u rows,both v cols⟩

def frame : Pins.Frame M (Count k (2*k+1)) where
  X := slots _ _
  Y := slots _ _
  mark := P.mark _
  valid := P.valid
  align := P.align
  lock := fun u v h => P.locks u v h (by omega)

def cycle : Cycle M where
  k := k
  two := P.two
  rows := P.rs.toEmbedding
  cols := P.cs.toEmbedding
  cell := fun i => (P.cells _ _).mpr ⟨false,P.edgeA i⟩
  nextCell := fun i => (P.cells _ _).mpr ⟨true,P.edgeB i⟩

end
end CyclicGrid.Frame.Pure
