import Mul5ProductAlternative
import UnrestrictedBooleanMul.N4.Flag

namespace UnrestrictedBooleanMul.LocalMul5

noncomputable section

/-- If all gates of a prefix are quadratic and their quadratic projections
lie in `E`, the prefix is controlled by the decomposable forms in `E`.
This is the containment form of flattening needed by the finite branching
arguments. It does not import the upstream N5 capacity or prefix modules. -/
theorem quadratic_prefix_contained {r j : Nat} (C : Circuit 10 r) (hj : j ≤ r)
    (E U : Submodule F₂ N5.TwoForm)
    (hquad : ∀ i : Fin r, i.val < j → N4.DegreeLE 2 (C.gate i))
    (hE : ∀ i : Fin r, i.val < j → quadraticProjection 10 (C.gate i) ∈ E)
    (hU : ∀ q ∈ E, N5.IsDecomposableTwo q → q ∈ U) :
    (wireSpace C.gate j).map (quadraticProjection 10) ≤ U := by
  let P := quadraticProjection 10
  apply (Submodule.map_le_iff_le_comap).2
  have hA : affine 10 ≤ U.comap P := by
    intro p hp
    change P p ∈ U
    rw [show P p = 0 from quadraticProjection_kills_affine 10 hp]
    exact U.zero_mem
  have hpre : ∀ k ≤ j, wireSpace C.gate k ≤ U.comap P := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [N4.wireSpace_zero]
      exact hA
    | succ k ih =>
      intro hkj
      let i : Fin r := ⟨k, by omega⟩
      have hi : i.val < j := show k < j by omega
      have hprev := ih (by omega)
      have hlow : wireSpace C.gate k ≤ N4.quadraticANFSpace 10 := by
        apply sup_le N4.affine_le_quadraticANFSpace
        apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, rfl⟩
        exact hquad l (by omega)
      have hp : P (C.left i) ∈ U := hprev (C.left_mem i)
      have hq : P (C.right i) ∈ U := hprev (C.right_mem i)
      have hgate : P (C.gate i) ∈ U := by
        rcases N5.quadratic_product_projection_alternative_ten (C.gate_eq i)
          (hlow (C.left_mem i)) (hlow (C.right_mem i)) (hquad i hi) with h | h
        · apply (Submodule.span_le.mpr ?_) h
          intro p hpq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpq
          rcases hpq with rfl | rfl
          · exact hp
          · exact hq
        · exact hU _ (hE i hi) h
      rw [N4.wireSpace_succ C.gate (show k < r by omega)]
      apply sup_le hprev
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact hgate
  exact hpre j le_rfl

end

end UnrestrictedBooleanMul.LocalMul5

#print axioms UnrestrictedBooleanMul.LocalMul5.quadratic_prefix_contained
