import Core.GridCycleWalls
import Core.SignedGridCompiler
namespace GridCycleWalls
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section

/-- Taking a permutation pattern restricts both old monotone band maps. -/
theorem hereditary {a b n k : ℕ} {M : Fin a → Fin b → Option Bool}
    {p : PermN n} {q : PermN k} (hp : p∈grid M n) (occ : 0<PatternLayers.occ q p) :
    q∈grid M k := by
  obtain ⟨x,y,H⟩ := (mem_filter.mp hp).2
  obtain ⟨r,c,hr,hc,eq⟩ := (occurs_iff q p).mp occ
  refine mem_filter.mpr ⟨mem_univ _,x ∘ r,y ∘ c,H.1.comp hr.monotone,H.2.1.comp hc.monotone,?_⟩
  intro i j rx cy
  have h := H.2.2 (r i) (r j) rx (by simpa only [eq,Function.comp_apply] using cy)
  obtain ⟨s,hs,ord⟩ := h
  refine ⟨s,by simpa only [eq,Function.comp_apply] using hs,?_⟩
  intro ij
  have o := ord (hr ij)
  cases s <;> simpa [eq,hc.lt_iff_lt] using o

/-- A finite forbidden set of a single length, uniform in the host sign matrix. -/
def forbidden (k : ℕ) : Finset (PermN (3*k)) := univ.filter fun p =>
  ∃ z : Fin k → Triple (3*k), (∀ i,Mixed p (z i)) ∧
    ∀ i j t, cutBy p (z i) t → cutBy p (z j) t → i=j

def upper (k : ℕ) : Family := fun _ => univ.filter fun p =>
  ∀ τ ∈ forbidden k,PatternLayers.occ τ p=0

theorem grid_subset_upper {a b n k : ℕ} (M : Fin a → Fin b → Option Bool)
    (lt : (a-1)+(b-1)<k) : grid M n ⊆ upper k n := by
  intro p hp; refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro τ ht; by_contra no
  obtain ⟨z,bad,sep⟩ := (mem_filter.mp ht).2
  exact exclude M τ z bad sep lt (hereditary hp (Nat.pos_of_ne_zero no))

/-- Canonical square semantics in the general matrix notation. -/
def squareMask (m : Fin 16) (i j : Fin 2) : Option Bool :=
  some (SignedSquare.signAt m (decide (i.val=1)) (decide (j.val=1)))
private def bin (r i : ℕ) : Fin 2 := if r ≤ i then 1 else 0
private theorem bin_side (r i : ℕ) : decide ((bin r i).val=1)=SignedSquare.side r i := by
  unfold bin SignedSquare.side; split_ifs <;> simp_all
private theorem bin_eq (r i j : ℕ) :
    bin r i=bin r j ↔ SignedSquare.side r i=SignedSquare.side r j := by
  unfold SignedSquare.side bin; split_ifs <;> simp_all <;> omega
private theorem bin_mono (r : ℕ) {n : ℕ} : Monotone (fun i : Fin n => bin r i.val) := by
  intro i j ij; change i.val ≤ j.val at ij; change bin r i.val ≤ bin r j.val; unfold bin; split_ifs <;> first | decide | omega
private theorem cut_rep {n : ℕ} (x : Fin n → Fin 2) (mx : Monotone x) :
    ∃ r ≤ n, ∀ i,bin r i.val=x i := by
  let r := boundary x 1
  have le : r≤n := min'_le _ _ (mem_insert_self ..)
  refine ⟨r,le,?_⟩; intro i
  have hh := (x i).isLt
  by_cases h : (x i).val=1
  · have le' : r ≤ i.val := by
      apply min'_le
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by change 1≤(x i).val;omega⟩,rfl⟩)
    exact Fin.ext (by simp [bin,le',h])
  · have lo : i.val<r := by
      apply (lt_min'_iff _ _).mpr; intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact i.isLt
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        have a : 1≤(x j).val := (mem_filter.mp hj).2
        apply lt_of_not_ge; intro ge; have b : (x j).val≤(x i).val := mx ge; omega
    exact Fin.ext (by simp [bin,lo.not_ge];omega)

theorem square_semantics (m : Fin 16) (n : ℕ) :
    grid (squareMask m) n=SignedSquare.family m n := by
  ext p; simp only [grid,SignedSquare.family,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨r,hr,ex⟩ := cut_rep x h.1
    obtain ⟨c,hc,ey⟩ := cut_rep y h.2.1
    refine ⟨r,hr,c,hc,?_⟩
    intro i j ij u v
    obtain ⟨s,e,o⟩ := h.2.2 i j (by rw [←ex i,←ex j]; exact (bin_eq ..).mpr u)
      (by rw [←ey (p i),←ey (p j)]; exact (bin_eq ..).mpr v)
    simp only [squareMask,←ex,←ey,bin_side,Option.some.injEq] at e
    rw [e]; have ord := o ij
    cases s with
    | false => simp_all [not_lt_of_ge (show p i≤p j from ord.le)]
    | true => simpa using ord
  · rintro ⟨r,_,c,_,f⟩
    refine ⟨_,_,bin_mono r,bin_mono c,?_⟩
    intro i j u v
    refine ⟨_,rfl,?_⟩; intro ij
    have h := f i j ij ((bin_eq ..).mp u) ((bin_eq ..).mp v)
    simp only [bin_side]
    cases e : SignedSquare.signAt m (SignedSquare.side r i.val) (SignedSquare.side c (p i).val) with
    | false =>
      have ne := p.injective.ne ij.ne
      simp only [e,decide_eq_false_iff_not] at h
      exact lt_of_le_of_ne (le_of_not_gt h) ne
    | true => simpa [e] using h

theorem square_reduction {R : Type*} [CommRing R] {n : ℕ} (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) :
    perC (grid (squareMask m) _) (SignedSquare.compiled m A)=A.permanent ∧
    detC (grid (squareMask m) _) (SignedSquare.signedBoard m A)=A.permanent := by
  rw [square_semantics]; exact SignedSquare.all_squares m A

end
end GridCycleWalls
