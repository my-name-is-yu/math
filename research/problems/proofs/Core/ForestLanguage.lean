import Core.ForestTrace
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls ForestRecognizer
open CyclicGrid.HostMarks (Vertex incidence)
variable {a b n : ℕ}
abbrev Machine (a b : ℕ) := Bool × State (Cell a b) (Ann a b) × Trace a b
def start : Machine a b := (true,{∅},false,fun _=>false)
def transition (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (z : Machine a b) (c : Cell a b) : Machine a b :=
  (z.1 && (M c.1 c.2).isSome,step (painted M (rowAx s) (colAx s)) z.2.1 c,
    traceStep (rowAx s) z.2.2 c)
def hasPaint (T : Test (Cell a b) (Ann a b)) (q : State (Cell a b) (Ann a b)) : Bool :=
  decide (∃ z∈q,T.finish z=true)
def finalTest (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (z : Machine a b) : Bool :=
  z.1 && !(hasPaint (painted M (rowAx s) (colAx s)) z.2.1) && !z.2.2.1
theorem prefix_eq (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool)
    (w : Fin n → Cell a b) (t : ℕ) (le:t≤n) :
    let z:=readPrefix (transition M s) start w t
    (z.1=true ↔ ∀ i : Fin n,i.val<t → (M (w i).1 (w i).2).isSome) ∧
    z.2.1=readPrefix (step (painted M (rowAx s) (colAx s))) {∅} w t ∧
    z.2.2=readPrefix (traceStep (rowAx s)) (false,fun _=>false) w t := by
  induction t with
  | zero => simp [readPrefix,start]
  | succ t ih =>
    have lt:t<n:=by omega
    obtain ⟨fst,paint,trace⟩:=ih (by omega)
    simp only [readPrefix,dif_pos lt,transition,Bool.and_eq_true,paint,trace,and_self,and_true]
    rw [fst]; constructor
    · rintro ⟨old,last⟩ i hi
      by_cases e:i=⟨t,lt⟩
      · simpa [e] using last
      · exact old i (by have:=Fin.val_ne_of_ne e;simp only at this;omega)
    · intro all;exact ⟨fun i hi=>all i (by omega),all ⟨t,lt⟩ (by simp)⟩

theorem accepts_any (T : Test (Cell a b) (Ann a b)) (w : Fin n → Cell a b) :
    accepts T (readPrefix (step T) {∅} w n) ↔ ∃ f,OK T w f n ∧ T.finish (seen w f n)=true := by
  cases n with
  | zero => simp [accepts,readPrefix,seen,OK]
  | succ n =>
    let : Nonempty (Ann a b):=⟨w 0,false⟩
    exact accepts_iff ..
theorem language_spec (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (dir : Direction M s)
    (w : Fin n → Cell a b) :
    let x:=rowAx s;let y:=colAx s;let f:=colors x w;let p:=perm x y w
    finalTest M s (readPrefix (transition M s) start w n)=true ↔
    (∀ i,(M (w i).1 (w i).2).isSome) ∧
    (¬∃ g,Grids M p g ∧ cost g<cost f) ∧ ¬ForestGreedy.Violation (dep p f s) (axisRank x w) := by
  let x:=rowAx s;let y:=colAx s
  obtain ⟨one,two,three⟩:=prefix_eq M s w n le_rfl
  let T:=painted M x y
  have paint (q : State (Cell a b) (Ann a b)) : hasPaint T q=true ↔ accepts T q := by simp [hasPaint,accepts]
  have all : (∀ i : Fin n,i.val<n → (M (w i).1 (w i).2).isSome) ↔ (∀ i,(M (w i).1 (w i).2).isSome) :=
    ⟨fun h i=>h i i.isLt,fun h i _=>h i⟩
  have cp:= (accepts_any T w).trans (painting_spec M x y (rx_ok _) (cy_ok _) w)
  have ct:=(trace_spec x w n le_rfl).1
  simp only [finalTest,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,one,all,two,three]
  change ((_ ∧ ¬hasPaint T _=true) ∧ ¬_=true) ↔ _
  rw [paint,cp,ct]
  constructor
  · rintro ⟨⟨v,c⟩,t⟩;exact ⟨v,c,fun bad=>t ((trace_violation x (rx_ok _) s w _ (own M s dir w v).2).mpr bad)⟩
  · rintro ⟨v,c,t⟩;exact ⟨⟨v,c⟩,fun bad=>t ((trace_violation x (rx_ok _) s w _ (own M s dir w v).2).mp bad)⟩

end ForestGrid
