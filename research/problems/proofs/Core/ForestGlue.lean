import Core.ForestPeel
import Core.ForestMerge
namespace ForestGrid
open Finset CyclicGrid CyclicGrid.HostGraph
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
omit [Fintype V] in
/-- Glue all prescribed strip orders. A new strip meets the old union inside
one old strip, where its order already agrees. -/
theorem glue {S : Edge V} {U : Finset V} (tree : Peel S U)
    (on : V → Fin n → Prop) (key : V → Fin n → ℕ)
    (inj : ∀ v,Function.Injective (key v))
    (edge : ∀ {v u i},v≠u → on v i → on u i → Adj S v u)
    (same : ∀ {v u i j},on v i → on u i → on v j → on u j →
      (key v i < key v j ↔ key u i < key u j)) :
    ∃ h : Fin n → ℕ, Function.Injective h ∧
      ∀ v∈U,∀ i j,on v i → on v j → key v i < key v j → h i < h j := by
  induction tree with
  | empty => exact ⟨Fin.val,Fin.val_injective,by simp⟩
  | @push U v fresh one prior ih =>
    obtain ⟨h,hi,old⟩:=ih
    let T:=univ.filter (on v)
    let K:=univ.filter (fun i=>∃ z∈U,on z i)
    have agree (i) (im:i∈K∩T) (j) (jm:j∈K∩T) : h i < h j ↔ key v i < key v j := by
      obtain ⟨⟨u,um,ui⟩,vi⟩:=(show (∃ z∈U,on z i) ∧ on v i by simpa [K,T] using im)
      obtain ⟨⟨u',um',uj⟩,vj⟩:=(show (∃ z∈U,on z j) ∧ on v j by simpa [K,T] using jm)
      have e:=one u um u' um' (edge (by rintro rfl;exact fresh um) vi ui)
        (edge (by rintro rfl;exact fresh um') vj uj)
      subst u'
      constructor
      · intro z;apply (same vi ui vj uj).mpr
        rcases lt_trichotomy (key u i) (key u j) with l|l|l
        · exact l
        · exact ((hi.ne (fun e=>by subst j;exact (lt_irrefl _ z))) (congrArg h (inj u l))).elim
        · exact (z.not_gt (old u um j i uj ui l)).elim
      · exact fun z=>old u um i j ui uj ((same vi ui vj uj).mp z)
    obtain ⟨g,gi,lo,ro⟩:=ForestMerge.merge K T h (key v) agree
    refine ⟨g,gi,fun z zm i j zi zj k=>?_⟩
    rcases mem_insert.mp zm with rfl|m
    · exact ro i (by simpa [T]) j (by simpa [T]) k
    · exact lo i (by simpa [K] using (show ∃ z∈U,on z i from ⟨_,m,zi⟩))
        j (by simpa [K] using (show ∃ z∈U,on z j from ⟨_,m,zj⟩)) (old z m i j zi zj k)
end
end ForestGrid
