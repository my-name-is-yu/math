import Core.Av321Geometry
namespace Av321Compiler
open Equiv Finset AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ}
variable (A : Matrix (Fin n) (Fin n) R)
abbrev Index := Fin (boardSize A)
def localRows (p : Perm (Index A)) := univ.filter (fun i => rk A i≠ck A (p i))
def globalWeight (p : Perm (Index A)) : R := weight (board A) p
def placements := (av (boardSize A)).filter fun p => ∀ i, board A i (p i)≠0

theorem per_supported :
    perC (av _) (board A) = ∑ p ∈ placements A, globalWeight A p := by
  unfold perC placements globalWeight
  rw [sum_filter]
  apply sum_congr rfl; intro p _
  split_ifs with h
  · rfl
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (not_ne_iff.mp hi)

theorem localRows_unique {p q : Perm (Index A)} (hp : p ∈ placements A)
    (hq : q ∈ placements A) (eq : localRows A p = localRows A q) : p=q := by
  obtain ⟨pav,ps⟩ := mem_filter.mp hp
  obtain ⟨qav,qs⟩ := mem_filter.mp hq
  have outside (i) (hi : i∉localRows A p) : p i=q i := by
    have hj := hi; rw [eq] at hj
    simp [localRows] at hi hj
    exact (ck_mono A).injective (hi.symm.trans hj)
  let S := localRows A p
  let e := S.orderEmbOfFin rfl
  have ea (z : Fin S.card) : e z ∈ S := S.orderEmbOfFin_mem rfl z
  have memloc (v : Perm (Index A)) (i : Index A) : i ∈ localRows A v ↔ i∈locals A v := by
    simp [localRows,locals]
  have mp : StrictMono (p ∘ e) := fun a b h =>
    (supported_iff_sorted A p ps).mp pav ((memloc ..).mp (ea a)) ((memloc ..).mp (ea b)) (e.strictMono h)
  have eqS : S = localRows A q := eq
  have mq : StrictMono (q ∘ e) := fun a b h =>
    (supported_iff_sorted A q qs).mp qav ((memloc ..).mp (by rw [←eqS]; exact ea a)) ((memloc ..).mp (by rw [←eqS]; exact ea b)) (e.strictMono h)
  have rng : Set.range (p ∘ e) = Set.range (q ∘ e) := by
    have cover (s t : Perm (Index A)) (hout : ∀ i∉S, s i=t i) :
        Set.range (s ∘ e) ⊆ Set.range (t ∘ e) := by
      rintro _ ⟨i,rfl⟩
      let j := t.symm (s (e i))
      have hj : j ∈ S := by
        by_contra h
        have h1 := hout j h
        have h2 : s j = s (e i) := h1.trans (t.apply_symm_apply _)
        have := s.injective h2
        exact h (this ▸ S.orderEmbOfFin_mem rfl i)
      have incl : j∈Set.range e := by rw [show Set.range e = S by exact range_orderEmbOfFin ..]; exact hj
      obtain ⟨k,hk⟩ := incl
      exact ⟨k,by change t (e k)=_; rw [hk]; exact t.apply_symm_apply _⟩
    exact Set.Subset.antisymm (cover p q outside) (cover q p (fun i h => (outside i h).symm))
  have same := mp.range_inj mq |>.mp rng
  apply Equiv.ext; intro i
  by_cases h : i∈S
  · have incl : i∈Set.range e := by rw [show Set.range e = S by exact range_orderEmbOfFin ..]; exact h
    obtain ⟨j,rfl⟩ := incl
    exact congrFun same j
  · exact outside _ h

theorem per_by_localRows :
    perC (av _) (board A) =
      ∑ s ∈ (placements A).image (localRows A),
        (∑ p ∈ (placements A).filter (fun p => localRows A p=s),globalWeight A p) := by
  rw [per_supported]
  exact (sum_fiberwise_of_maps_to (by intro i hi; exact mem_image_of_mem _ hi) _).symm

end
end Av321Compiler
