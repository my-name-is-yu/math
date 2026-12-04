import Core.GridHostForest
namespace ForestGrid
open Finset CyclicGrid CyclicGrid.HostGraph
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Edge (V : Type) := V → V → Option Bool
/-- An elimination order growing a forest by at most one old neighbor per vertex. -/
inductive Peel (S : Edge V) : Finset V → Prop
  | empty : Peel S ∅
  | push {U : Finset V} (v : V) (fresh : v∉U)
      (unique : ∀ i∈U,∀ j∈U,Adj S v i → Adj S v j → i=j)
      (prior : Peel S U) : Peel S (insert v U)

theorem peel_of_forest {S : Edge V} (forest : ForestOutside S ∅) (U : Finset V) : Peel S U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : U=∅
    · subst U;exact .empty
    · have leaf : ∃ v∈U,∀ i∈U,∀ j∈U,Adj S v i → Adj S v j → i=j := by
        by_contra! bad
        have two : TwoNeighbors S (U : Set V) := by
          intro v hv;obtain ⟨i,hi,j,hj,vi,vj,ne⟩:=bad v hv
          exact ⟨i,hi,j,hj,ne,vi,vj⟩
        have :=forest U (by simp) two
        exact h (by simpa using this)
      obtain ⟨v,has,one⟩:=leaf
      rw [←insert_erase has]
      exact .push v (by simp) (fun i hi j hj=>one _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj))
        (ih _ (erase_ssubset has))

omit [Fintype V] in
theorem orientation {S : Edge V} (sym : ∀ i j,S i j=S j i) (diag : ∀ i,S i i=none)
    {U : Finset V} (h : Peel S U) :
    ∃ s : V → Bool,∀ i∈U,∀ j∈U,∀ t,S i j=some t → t=(s i ^^ s j) := by
  induction h with
  | empty => exact ⟨fun _=>false,by simp⟩
  | @push U v fresh one prior ih =>
    obtain ⟨s,ok⟩:=ih
    let d:=if h:∃ i∈U,Adj S v i then s h.choose ^^ (S v h.choose).getD false else false
    let f:=Function.update s v d
    have atv : f v=d:=Function.update_self ..
    have old {i} (m:i∈U) : f i=s i:=Function.update_of_ne (show i≠v by rintro rfl;exact fresh m) ..
    have edge {j} (m:j∈U) {t} (e:S v j=some t) : t=(f v ^^ f j) := by
      have hj:Adj S v j:=by simp [Adj,e]
      have has:∃ i∈U,Adj S v i:=⟨_,m,hj⟩
      have eq:=one _ has.choose_spec.1 j m has.choose_spec.2 hj
      rw [atv,old m];simp [d,has,eq,e];cases s j <;> cases t <;> rfl
    refine ⟨f,?_⟩;intro i hi j hj t e
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · simp [diag] at e
    · exact edge oj e
    · rw [Bool.xor_comm];exact edge oi ((sym ..).trans e)
    · rw [old oi,old oj];exact ok i oi j oj t e
end
end ForestGrid
