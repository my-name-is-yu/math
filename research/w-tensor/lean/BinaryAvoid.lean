import BinaryCritical
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K I : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype I]

/-- All simple-sheet and denominator conditions hold outside finitely many base times. -/
theorem good_base_times (g q P : I → K[X])
    (degree : ∀ i, (q i).natDegree < (g i).natDegree)
    (cop : ∀ i, IsCoprime (g i) (q i)) (pn : ∀ i, P i ≠ 0) :
    ∃ bad : Finset K, ∀ t ∉ bad, ∀ z : I → K,
      (∀ i, (g i).eval (z i)=t*(q i).eval (z i)) →
      (∀ i, (g i).derivative.eval (z i)-t*(q i).derivative.eval (z i) ≠ 0) ∧
      t*(∏ i,(P i).eval (z i)) ≠ 0 := by
  classical
  choose bad simple using fun i => BinaryBlock.cofinite_separable_pencil
    ((cop i).neg_right) (Nat.zero_lt_of_lt (degree i))
  let times (i : I) := (P i).roots.toFinset.image fun x => (g i).eval x/(q i).eval x
  refine ⟨insert 0 (Finset.univ.biUnion fun i => bad i ∪ times i),?_⟩
  intro t good z loc
  have tn : t ≠ 0 := fun h => good (h ▸ Finset.mem_insert_self ..)
  have skip (i : I) : t ∉ bad i ∪ times i := fun m => good
    (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩))
  constructor
  · intro i
    have h := simple i t (fun hm => skip i (Finset.mem_union_left _ hm))
    have root : aeval (z i) (g i + C t * -(q i))=0 := by simp [loc i]
    have val := h.aeval_derivative_ne_zero root
    simpa [aeval_def,sub_eq_add_neg] using val
  · apply mul_ne_zero tn (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _ hp
    have all := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp (cop i) (z i)
    have qn : (q i).eval (z i) ≠ 0 := by
      intro zero
      simpa [zero,loc i] using all
    apply skip i (Finset.mem_union_right _ ?_)
    apply Finset.mem_image.mpr
    exact ⟨z i, Multiset.mem_toFinset.mpr ((mem_roots (pn i)).mpr hp),
      (div_eq_iff qn).mpr (loc i)⟩

/-- Finite exceptional base fibers are removed before any projection to cut parameters. -/
theorem avoid_base_times (g q L P : I → K[X]) (badT : Finset K)
    (degree : ∀ i, (q i).natDegree < (g i).natDegree)
    (basefree : ∀ (t : K) (z : I → K), (∀ i, (g i).eval (z i)=t*(q i).eval (z i)) →
      t*(∏ i,(P i).eval (z i))=0 → (∏ i,(L i).eval (z i)) ≠ 0) :
    ∃ bad : Finset K, ∀ e ∉ bad, ∀ (t : K) (z : I → K),
      (∀ i, (g i).eval (z i)=t*(q i).eval (z i)) →
      (∏ i,(L i).eval (z i))=e*t*∏ i,(P i).eval (z i) → t ∉ badT := by
  classical
  let tuples (t : K) := Fintype.piFinset fun i => (g i-C t*q i).roots.toFinset
  let ratio (t : K) (z : I → K) := (∏ i,(L i).eval (z i))/(t*∏ i,(P i).eval (z i))
  refine ⟨badT.biUnion fun t => (tuples t).image (ratio t),?_⟩
  intro e he t z loc eq ht
  have hn : t*(∏ i,(P i).eval (z i)) ≠ 0 := fun h =>
    basefree t z loc h (by simpa [mul_assoc,h] using eq)
  apply he (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨z,?_,?_⟩⟩)
  · apply Fintype.mem_piFinset.mpr
    intro i
    have non : g i-C t*q i ≠ 0 := by
      intro zero
      have hd := congrArg natDegree (sub_eq_zero.mp zero)
      have le := natDegree_C_mul_le t (q i)
      have lt := degree i
      omega
    exact Multiset.mem_toFinset.mpr ((mem_roots non).mpr (by simp [loc i]))
  · exact (div_eq_iff hn).mpr (by rw [← mul_assoc];exact eq)

#print axioms good_base_times
#print axioms avoid_base_times
end
end WTensor.BinaryCover
