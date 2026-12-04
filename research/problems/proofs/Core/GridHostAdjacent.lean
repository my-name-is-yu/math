import Core.GridCycleHost

namespace CyclicGrid.Frame.Pure
open Equiv Finset Pins GridCycleWalls AvoidanceClasses
noncomputable section
open Classical
universe u
variable {k q : ℕ} {T M : Fin k → Fin k → Option Bool}

/-- Every consecutive pair of bands has a common neighbour in the chosen cycle. -/
def Adjacent (E : Bool → Perm (Fin k)) : Prop :=
  ∀ (r z : Fin k), r.val+1=z.val →
    ∃ i, (E false i=r ∧ E true i=z) ∨ (E false i=z ∧ E true i=r)

private theorem endpoints (E : Bool → Perm (Fin k)) (s : Bool → Fin k → Bool)
    (adj : Adjacent E) (f : Ends k → Fin k)
    (mono : ∀ r z : Fin k,r<z → ∀ b c : Bool,f (r,b)≤f (z,c))
    (apart : ∀ i b,f (E false i,b ^^ s false i)≠f (E true i,b ^^ s true i)) :
    ∀ r b,f (r,b)=r := by
  have cancel (x y : Bool) : (x ^^ y ^^ y)=x := by cases x <;> cases y <;> rfl
  have step (r z : Fin k) (h : r.val+1=z.val) (b : Bool) :
      (∃ c,f (r,b)<f (z,c)) ∧ (∃ c,f (r,c)<f (z,b)) := by
    have le := mono r z (by omega)
    obtain ⟨i,⟨l,h'⟩|⟨l,h'⟩⟩ := adj r z h
    · have a := apart i (b ^^ s false i)
      have d := apart i (b ^^ s true i)
      simp only [l,h',cancel] at a d
      exact ⟨⟨_,lt_of_le_of_ne (le ..) a⟩,⟨_,lt_of_le_of_ne (le ..) d⟩⟩
    · have a := apart i (b ^^ s true i)
      have d := apart i (b ^^ s false i)
      simp only [l,h',cancel] at a d
      exact ⟨⟨_,lt_of_le_of_ne (le ..) a.symm⟩,⟨_,lt_of_le_of_ne (le ..) d.symm⟩⟩
  have low (j : ℕ) (h : j<k) (b : Bool) : j≤(f (⟨j,h⟩,b)).val := by
    induction j generalizing b with
    | zero => omega
    | succ j ih =>
      obtain ⟨c,hc⟩ := (step ⟨j,by omega⟩ ⟨j+1,h⟩ rfl b).2
      have := ih (by omega) c
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hc)
  let rec high (r : Fin k) (b : Bool) : (f (r,b)).val≤r.val := by
    by_cases h : r.val+1<k
    · obtain ⟨c,hc⟩ := (step r ⟨r.val+1,h⟩ rfl b).1
      have up := high ⟨r.val+1,h⟩ c
      change (f (r,b)).val < _ at hc
      simp only at up;omega
    · have := (f (r,b)).isLt;omega
  termination_by k-r.val
  exact fun r b => Fin.ext (le_antisymm (high r b) (low r.val r.isLt b))

private theorem neighbours {E : Bool → Ends k ≃ Ends k} {p : PermN (Count k q)}
    {x y : Fin (Count k q) → Fin k} (fit : Fits M p x y) (l : Fin q)
    (one : Clean (blocks k q) x l) (two : Clean (blocks k q) y l)
    (maps : ∀ e i z,p (addr e i z)=addr (E (bit z) e) i z)
    (sep : ∀ e,(E false e).1≠(E true e).1) (e : Ends k) :
    y (addr (E false e) l 0)≠y (addr (E true e) l 0) := by
  intro eq
  apply apart fit e l (one e)
  · intro z;rw [maps,maps]
    change _=y (addr (E false e) l 0)
    have h := two (E (bit z) e) z
    change y (addr _ l z)=y (addr _ l 0) at h
    rw [h];cases bit z <;> first | rfl | exact eq.symm
  · rw [maps,maps,band_addr,band_addr];rfl
  · rw [maps,maps,band_addr,band_addr];exact sep e

theorem host_locks (P : Pure T) (ar : Adjacent (fun d => (P.edge d).symm))
    (ac : Adjacent P.edge) (x y : Fin (Count k q) → Fin k)
    (fit : Fits M (P.mark q) x y) (budget : 2*k<q) :
    Locks (slots k q) x ∧ Locks (slots k q) y := by
  obtain ⟨l,cx,cy⟩ := clean_block (blocks k q) (blocks k q) x y fit.1 fit.2.1 budget
  have lock (v : Fin (Count k q) → Fin k) (mv : Monotone v)
      (E : Bool → Perm (Fin k)) (s : Bool → Fin k → Bool) (adj : Adjacent E)
      (sep : ∀ i b,v (addr (E false i,b ^^ s false i) l 0) ≠ v (addr (E true i,b ^^ s true i) l 0)) :
      Locks (slots k q) v := by
    let f (e : Ends k) := v (addr e l 0)
    have fix := endpoints E s adj f (fun _ _ h _ _ => mv (strip_lt h ..).le) sep
    intro r
    have lo:=before_gap (r,false) l 0;have hi:=before_gap (r,true) l 0
    simp only [Bool.not_false,Bool.not_true,decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at lo hi
    exact ⟨⟨_,lo,fix r false⟩,⟨_,hi,fix r true⟩⟩
  refine ⟨lock x fit.1 _ (fun d i => P.sign d ((P.edge d).symm i)) ar ?_,
    lock y fit.2.1 _ P.sign ac ?_⟩
  · intro i b
    apply neighbours (E:=fun d => (P.liftEdge d).symm) (fits_inv fit) l cy cx P.backward _ (i,b)
    intro e h
    change (P.edge false).symm e.1=(P.edge true).symm e.1 at h
    have eq := congrArg (P.edge true) h
    rw [Equiv.apply_symm_apply] at eq
    exact P.sep ((P.edge false).symm e.1) (by simpa using eq.symm)
  · exact fun i b => neighbours fit l cx cy P.forward (fun e => P.sep e.1) (i,b)

def hostFrame (P : Pure T) (keep : ∀ r c s,T r c=some s → M r c=some s)
    (ar : Adjacent (fun d => (P.edge d).symm)) (ac : Adjacent P.edge) :
    Pins.Frame M (Count k (2*k+1)) where
  X := slots _ _
  Y := slots _ _
  mark := P.mark _
  valid := by
    refine ⟨(slots ..).mono,(slots ..).mono,?_⟩
    intro i j x y
    obtain ⟨s,hs,ord⟩ := P.valid.2.2 i j x y
    exact ⟨s,keep _ _ _ hs,ord⟩
  align := by
    intro j s hs
    obtain ⟨d,hd,_⟩ := P.valid.2.2 j j rfl rfl
    have eq := Option.some.inj ((keep _ _ _ hd).symm.trans hs)
    exact eq ▸ P.align j d hd
  lock := fun _ _ fit => P.host_locks ar ac _ _ fit (by omega)

/-- Extra cells may have any sign. No assumption on individual permutations or cuts. -/
theorem adjacent_host_target (P : Pure T) (keep : ∀ r c s,T r c=some s → M r c=some s)
    (ar : Adjacent (fun d => (P.edge d).symm)) (ac : Adjacent P.edge) (n : ℕ) :
    ∃ d ≤ 15*(n+1)^7+k*(8*(2*k+1)), ∃ B D : Matrix (Fin d) (Fin d) (CyclicGrid.Entry n),
      ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        perC (grid M d) (B.map (CyclicGrid.Entry.eval A))=A.permanent ∧
        detC (grid M d) (D.map (CyclicGrid.Entry.eval A))=A.permanent := by
  let C : Cycle M := { P.cycle with
    cell := fun i => by obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (P.cycle.cell i);rw [keep _ _ _ hs];rfl
    nextCell := fun i => by obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (P.cycle.nextCell i);rw [keep _ _ _ hs];rfl }
  have hk:=P.two
  exact ⟨_,Nat.add_le_add_right (base_size (inputVars n)) _,
    Pins.literal_frame C (P.hostFrame keep ar ac) n (Nat.mul_pos (by omega) (by positivity))⟩

end
end CyclicGrid.Frame.Pure
