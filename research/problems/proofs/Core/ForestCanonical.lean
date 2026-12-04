import Core.ForestLanguage
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls
open CyclicGrid.HostMarks (Vertex incidence)
noncomputable section
open Classical
variable {a b n : ℕ}
def chosenWords (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (n : ℕ) :=
  accepted (transition M s) start {z | finalTest M s z=true} n

theorem mem_chosen (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool)
    (w : Fin n → Cell a b) : w∈chosenWords M s n ↔ finalTest M s (readPrefix (transition M s) start w n)=true := by simp [chosenWords,accepted]
theorem min_grids (M : Fin a → Fin b → Option Bool) (p : PermN n) (h:p∈grid M n) :
    ∃ f,Grids M p f ∧ ¬∃ g,Grids M p g ∧ cost g<cost f := by
  let C:=(univ.filter (Grids M p)).image cost
  have ne : C.Nonempty := by obtain ⟨f,ok⟩:=(grid_iff M p).mp h;exact ⟨_,mem_image.mpr ⟨f,by simp [ok],rfl⟩⟩
  obtain ⟨f,ok,e⟩:=mem_image.mp (min'_mem C ne)
  refine ⟨f,(mem_filter.mp ok).2,?_⟩
  rintro ⟨g,hg,lt⟩;have l:=min'_le C _ (mem_image.mpr ⟨g,by simp [hg],rfl⟩)
  rw [←e] at l;exact l.not_gt lt

/-- Choose the least physical-row coloring, then its least admissible schedule. -/
theorem forest_image (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (dir : Direction M s)
    (tree : Peel (incidence M) univ) (n : ℕ) :
    (chosenWords M s n).image (perm (rowAx s) (colAx s))=grid M n := by
  ext p;constructor
  · intro h;obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    have z:=(language_spec M s dir w).mp ((mem_chosen M s w).mp hw)
    exact (grid_iff ..).mpr ⟨_,(own M s dir w z.1).1⟩
  · intro h;obtain ⟨f,ok,least⟩:=min_grids M p h
    obtain ⟨v,ord,can⟩:=ForestGreedy.exists_canonical (forest_sched M s dir tree p f ok)
    let w:=f ∘ v
    obtain ⟨r,c⟩:=decode M s p f ok v ord
    change axisRank (rowAx s) w=v at r;change axisRank (colAx s) w=v.trans p at c
    have val:perm (rowAx s) (colAx s) w=p := by ext i;simp [perm,r,c]
    have color:colors (rowAx s) w=f := by funext i;simp [colors,r,w]
    refine mem_image.mpr ⟨w,(mem_chosen ..).mpr ((language_spec M s dir w).mpr ?_),val⟩
    exact ⟨fun i=>ok.1 (v i),by simpa [val,color] using least,by simpa [val,color,r] using can⟩

theorem forest_unique (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (dir : Direction M s) :
    Set.InjOn (perm (rowAx s) (colAx s)) (chosenWords M s n : Set (Fin n → Cell a b)) := by
  intro w hw z hz eq
  let x:=rowAx s;let y:=colAx s
  let p:=perm x y w
  let f:=colors x w;let g:=colors x z
  obtain ⟨wv,wc,wt⟩:=(language_spec M s dir w).mp ((mem_chosen ..).mp hw)
  obtain ⟨zv,zc,zt⟩:=(language_spec M s dir z).mp ((mem_chosen ..).mp hz)
  obtain ⟨gf,of'⟩:=own M s dir w wv
  obtain ⟨gg,og⟩:=own M s dir z zv
  rw [←eq] at gg og zc zt
  have e:f=g := cost_inj (le_antisymm (le_of_not_gt (fun h=>wc ⟨g,gg,h⟩)) (le_of_not_gt (fun h=>zc ⟨f,gf,h⟩)))
  change colors x w=colors x z at e
  rw [←e] at og zt
  have t:=ForestGreedy.unique of' og wt zt
  funext i;have h:=congrFun e (axisRank x w i)
  change axisRank x w=axisRank x z at t
  have rhs : colors x z (axisRank x w i)=z i := by rw [t];simp [colors]
  simpa [colors] using h.trans rhs

end
end ForestGrid
