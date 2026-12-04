import Core.ForestGlue
import Core.ForestGreedy
import Core.ForestRecolor
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls
open CyclicGrid.HostMarks (Vertex incidence)
noncomputable section
open Classical
variable {a b n : ℕ}
abbrev Direction (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) :=
  ∀ i j d,M i j=some d → d=(s (.inl i) ^^ s (.inr j))
def port (s : Bool) (i : Fin n) : Fin n := if s then i.rev else i
theorem port_inj (s : Bool) : Function.Injective (@port n s) := by cases s <;> simp [port,Function.Injective]
def atBand (f : Fin n → Cell a b) : Vertex a b → Fin n → Prop
  | .inl v,i => (f i).1=v
  | .inr v,i => (f i).2=v
def clock (p : PermN n) (s : Vertex a b → Bool) (v : Vertex a b) (i : Fin n) : Fin n :=
  port (s v) (match v with | .inl _=>i | .inr _=>p i)
def dep (p : PermN n) (f : Fin n → Cell a b) (s : Vertex a b → Bool) (i j : Fin n) :=
  ∃ v,atBand f v i ∧ atBand f v j ∧ clock p s v i < clock p s v j
def overlap (u v : Cell a b) := u.1=v.1 ∨ u.2=v.2
theorem dep_either (p : PermN n) (f : Fin n → Cell a b) (s : Vertex a b → Bool) {i j} (ne:i≠j) :
    overlap (f i) (f j) ↔ dep p f s i j ∨ dep p f s j i := by
  have both (v : Vertex a b) (x:atBand f v i) (y:atBand f v j) : dep p f s i j ∨ dep p f s j i := by
    have neq : clock p s v i≠clock p s v j := (port_inj _).ne (by cases v <;> first | exact ne | exact p.injective.ne ne)
    rcases lt_or_gt_of_ne neq with lt|gt
    · exact Or.inl ⟨v,x,y,lt⟩
    · exact Or.inr ⟨v,y,x,gt⟩
  constructor
  · rintro (x|x)
    · exact both (.inl _) rfl x.symm
    · exact both (.inr _) rfl x.symm
  · rintro (⟨v,x,y,_⟩|⟨v,x,y,_⟩) <;> cases v <;>
      first | exact Or.inl (x.trans y.symm) | exact Or.inr (x.trans y.symm) |
        exact Or.inl (y.trans x.symm) | exact Or.inr (y.trans x.symm)

theorem forest_sched (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (dir : Direction M s)
    (tree : Peel (incidence M) univ) (p : PermN n) (f : Fin n → Cell a b) (g : Grids M p f) :
    ∃ v,ForestGreedy.Sched (dep p f s) v := by
  have fit:=(grids_iff ..).mp g
  have edge {u v : Vertex a b} {i} (ne:u≠v) (x:atBand f u i) (y:atBand f v i) :
      CyclicGrid.HostGraph.Adj (incidence M) u v := by
    cases u with
    | inl r => cases v with
      | inl r' => exact (ne (congrArg Sum.inl (x.symm.trans y))).elim
      | inr c => exact x ▸ y ▸ g.1 i
    | inr c => cases v with
      | inl r => exact x ▸ y ▸ g.1 i
      | inr c' => exact (ne (congrArg Sum.inr (x.symm.trans y))).elim
  have cross (r : Fin a) (c : Fin b) (i j) (xi:(f i).1=r) (yi:(f i).2=c)
      (xj:(f j).1=r) (yj:(f j).2=c) :
      clock p s (.inl r) i < clock p s (.inl r) j ↔ clock p s (.inr c) i < clock p s (.inr c) j := by
    have xy:=Prod.ext (xi.trans xj.symm) (yi.trans yj.symm)
    by_cases eq : i=j
    · subst j;simp
    have h:= (Bool.and_eq_true_iff.mp (g.2 i j eq)).2
    have hh : M r c=some (decide (i<j) ^^ decide (p i<p j)) := by
      rw [←xi,←yi,xy];simpa only [xy,ne_self_iff_false,decide_false,Bool.false_or,decide_eq_true_eq] using h
    have d:=dir _ _ _ hh
    have neq:=p.injective.ne eq
    change port _ i < port _ j ↔ port _ (p i) < port _ (p j)
    cases u:s (.inl r) <;> cases v:s (.inr c) <;>
      rcases lt_or_gt_of_ne eq with l|l <;> rcases lt_or_gt_of_ne neq with k|k <;>
      simp_all only [port,Fin.rev_lt_rev,Bool.false_eq_true,↓reduceIte,l.not_gt,k.not_gt,
        decide_true,decide_false,Bool.false_xor,Bool.xor_false,Bool.true_xor,Bool.not_true,
        Bool.true_eq_false,iff_self]
  have both {u v : Vertex a b} {i j} (xi:atBand f u i) (yi:atBand f v i)
      (xj:atBand f u j) (yj:atBand f v j) :
      (clock p s u i).val < (clock p s u j).val ↔ (clock p s v i).val < (clock p s v j).val := by
    cases u with
    | inl r => cases v with
      | inl r' => rw [show r=r' from xi.symm.trans yi]
      | inr c => exact cross r c i j xi yi xj yj
    | inr c => cases v with
      | inl r => exact (cross r c i j yi xi yj xj).symm
      | inr c' => rw [show c=c' from xi.symm.trans yi]
  obtain ⟨h,hi,mono⟩:=glue tree (atBand f) (fun v i=>(clock p s v i).val) (fun v=>by
    cases v <;> first | exact Fin.val_injective.comp (port_inj _) | exact Fin.val_injective.comp ((port_inj _).comp p.injective)) edge both
  refine ⟨Tuple.sort h,fun i j ⟨v,vi,vj,l⟩=>?_⟩
  have order:=(Tuple.monotone_sort h).strictMono_of_injective (hi.comp (Tuple.sort h).injective)
  exact order.lt_iff_lt.mp (by simpa using mono v (mem_univ _) i j vi vj l)
end
end ForestGrid
