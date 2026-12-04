import Core.ForestDecode
namespace ForestGrid
open EasyGrid Finset AvoidanceClasses Equiv
variable {a b n : ℕ}

/-- Each bit remembers an earlier larger row since the last shared band.
The first bit latches an out-of-order independent move. -/
abbrev Trace (a b : ℕ) := Bool × (Cell a b → Bool)
def traceStep (x : Axis (Cell a b)) (z : Trace a b) (c : Cell a b) : Trace a b :=
  (z.1 || z.2 c,fun v=> decide (c.1≠v.1 ∧ c.2≠v.2) && (z.2 v || !forward x c v))
def OpenMove (x : Axis (Cell a b)) (w : Fin n → Cell a b) (t : ℕ) (v : Cell a b) :=
  ∃ i,i.val<t ∧ forward x (w i) v=false ∧ ∀ k : Fin n,i≤k → k.val<t → ¬overlap (w k) v
def ClosedMove (x : Axis (Cell a b)) (w : Fin n → Cell a b) (t : ℕ) :=
  ∃ j : Fin n,j.val<t ∧ OpenMove x w j.val (w j)

theorem open_succ (x : Axis (Cell a b)) (w : Fin n → Cell a b) (j : Fin n) (v : Cell a b) :
    OpenMove x w (j.val+1) v ↔ ¬overlap (w j) v ∧
      (OpenMove x w j.val v ∨ forward x (w j) v=false) := by
  constructor
  · rintro ⟨i,h,small,all⟩
    have ij:i≤j := by change i.val≤j.val;omega
    refine ⟨all j ij (by omega),?_⟩
    rcases eq_or_lt_of_le ij with rfl|lt
    · exact Or.inr small
    · exact Or.inl ⟨i,lt,small,fun k hk hkj=>all k hk (by omega)⟩
  · rintro ⟨no,old|sm⟩
    · obtain ⟨i,hi,small,all⟩:=old
      refine ⟨i,by omega,small,fun k hk hkj=>?_⟩
      by_cases e:k=j
      · simpa [e] using no
      · exact all k hk (by have:=Fin.val_ne_of_ne e;omega)
    · exact ⟨j,by omega,sm,fun k hk hkj=>by
        have e:k=j:=Fin.ext (by change j.val≤k.val at hk;omega)
        simpa [e] using no⟩

theorem trace_spec (x : Axis (Cell a b)) (w : Fin n → Cell a b) (t : ℕ) (le:t≤n) :
    let z:=readPrefix (traceStep x) (false,fun _=>false) w t
    (z.1=true ↔ ClosedMove x w t) ∧ ∀ c,z.2 c=true ↔ OpenMove x w t c := by
  induction t with
  | zero => simp [readPrefix,ClosedMove,OpenMove]
  | succ t ih =>
    have lt:t<n:=by omega
    let j : Fin n := ⟨t,lt⟩
    obtain ⟨first,second⟩:=ih (by omega)
    simp only [readPrefix,dif_pos lt,traceStep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rw [first,second];change ClosedMove x w t ∨ OpenMove x w t (w j) ↔ _
      constructor
      · rintro (⟨i,h,ok⟩|ok)
        · exact ⟨i,by omega,ok⟩
        · exact ⟨j,by dsimp [j];omega,ok⟩
      · rintro ⟨i,h,ok⟩;by_cases e:i=j
        · subst i;exact Or.inr ok
        · exact Or.inl ⟨i,by have:=Fin.val_ne_of_ne e;dsimp [j] at this;omega,ok⟩
    · intro c;rw [second];change _ ↔ OpenMove x w (j.val+1) c
      rw [open_succ];simp [overlap,not_or,j]

theorem trace_violation (x : Axis (Cell a b)) (co : Coherent x) (s : CyclicGrid.HostMarks.Vertex a b → Bool)
    (w : Fin n → Cell a b) (p : PermN n)
    (ok : ForestGreedy.Sched (dep p (colors x w) s) (axisRank x w)) :
    ClosedMove x w n ↔ ForestGreedy.Violation (dep p (colors x w) s) (axisRank x w) := by
  let r:=axisRank x w
  have pair (i j : Fin n) (lt:i<j) : overlap (w i) (w j) ↔ dep p (colors x w) s (r i) (r j) := by
    have e:=dep_either p (colors x w) s (r.injective.ne lt.ne)
    have no:¬dep p (colors x w) s (r j) (r i):=by
      intro d;have h:=ok _ _ d; simpa only [r,Equiv.symm_apply_apply] using (lt.not_gt (by simpa [r] using h))
    simpa [colors,r,no] using e
  have cmp (i j : Fin n) (lt:i<j) : forward x (w i) (w j)=false ↔ r j<r i := by
    rw [forward_eq x co w lt,decide_eq_false_iff_not];have:=r.injective.ne lt.ne
    change ¬r i<r j ↔ _;omega
  constructor
  · rintro ⟨j,_,i,lt,fl,all⟩
    exact ⟨i,j,lt,(cmp i j lt).mp fl,fun k ki kj d=>all k ki kj ((pair k j kj).mpr d)⟩
  · rintro ⟨i,j,lt,fl,all⟩
    exact ⟨j,j.isLt,i,lt,(cmp i j lt).mpr fl,fun k ki kj d=>all k ki kj ((pair k j kj).mp d)⟩
end ForestGrid
