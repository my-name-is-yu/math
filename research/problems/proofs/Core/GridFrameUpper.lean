import Core.GridCycleGeneral
namespace CyclicGrid.Pins
open Equiv Finset AvoidanceClasses GridCycleWalls PatternLayers
noncomputable section
open Classical
universe u
variable {a b t n : ℕ} {M : Fin a → Fin b → Option Bool}

/-- Avoid all permutations of lengths t,t+1,t+2 that fail the given grid. -/
def localUpper (M : Fin a → Fin b → Option Bool) (t : ℕ) : Family := fun _ =>
  univ.filter fun p => ∀ l : Fin 3,∀ w : PermN (l.val+t),0<occ w p → w∈grid M _
theorem subset_localUpper (M : Fin a → Fin b → Option Bool) (t n : ℕ) :
    grid M n⊆localUpper M t n := fun _ hp => mem_filter.mpr ⟨mem_univ _,fun _ _ => hereditary hp⟩

theorem local_force (F : Frame M t) (x : Fin n → Fin a) (y : Fin n → Fin b)
    (mx : Monotone x) (my : Monotone y) (p : PermN n)
    (h : pad F x y p∈localUpper M t _) : Fits M p x y := by
  obtain ⟨_,short⟩ := mem_filter.mp h
  refine ⟨mx,my,?_⟩
  intro i j eqX eqY
  let S : Rows n ({i,j} : Finset (Fin n)).card := ⟨{i,j},rfl⟩
  let r := row S
  let w := std p S
  let c := fun z => p (r (w.symm z))
  have rm : StrictMono r := (row S).strictMono
  have cm : StrictMono c := by
    intro u v le;apply (std_lt ..).mp;change w (w.symm u)<w (w.symm v);simpa
  have match' (z) : p (r z)=c (w z) := by simp [c]
  have le : S.val.card≤2 := by
    change ({i,j} : Finset _).card≤2
    exact (card_insert_le ..).trans (by simp)
  have valid := force F (x ∘ r) (y ∘ c) (mx.comp rm.monotone) (my.comp cm.monotone) w
    (short ⟨S.val.card,by omega⟩ _ (pad_occurs F x y mx my p w r c rm cm match'))
  have reach (z : Fin n) (hz : z∈S.val) : ∃ u,r u=z := by
    rw [←row_univ S] at hz;obtain ⟨u,_,e⟩:=mem_map.mp hz;exact ⟨u,e⟩
  obtain ⟨u,hu⟩ := reach i (by simp [S]);obtain ⟨v,hv⟩ := reach j (by simp [S])
  have z:=valid.2.2 u v (by simpa only [Function.comp_apply,hu,hv] using eqX)
    (by simpa only [Function.comp_apply,←match',hu,hv] using eqY)
  obtain ⟨s,cell,ord⟩ := z
  refine ⟨s,(by simpa only [Function.comp_apply,←match',hu] using cell),?_⟩
  intro ij;have lt : u<v := rm.lt_iff_lt.mp (by simpa only [hu,hv] using ij)
  have z:=ord lt;cases s
  · exact (by simpa only [←match',hu,hv] using cm z : p i<p j)
  · exact (by simpa only [←match',hu,hv] using cm z : p j<p i)

theorem local_sandwich (F : Frame M t) (x : Fin n → Fin a) (y : Fin n → Fin b)
    (mx : Monotone x) (my : Monotone y) (p : PermN n) (D : Finset (PermN (n+t)))
    (lo : grid M _⊆D) (hi : D⊆localUpper M t _) :
    pad F x y p∈D ↔ Fits M p x y := ⟨fun h => local_force F x y mx my p (hi h),fun h => lo (accept F x y p h)⟩
end
end CyclicGrid.Pins
