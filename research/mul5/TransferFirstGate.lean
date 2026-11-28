import UnrestrictedBooleanMul.CircuitPruning
import UnrestrictedBooleanMul.N4.Degree
import UnrestrictedBooleanMul.N4.Target
import Slack

namespace UnrestrictedBooleanMul

noncomputable section

/-- If the affine-augmented target contains no nonaffine product of two
affine forms, one spare gate is insufficient for any high direction in a
nonredundant circuit. The obstruction uses the actual first AND. -/
theorem Circuit.quadratic_of_one_spare_no_affine_product {n k : Nat} (C : Circuit n k)
    (T : Submodule F₂ (ANF n))
    (hA : affine n ≤ T) (hTQ : T ≤ N4.quadraticANFSpace n) (hTW : T ≤ C.finalWire)
    (hprod : ∀ p q, p ∈ affine n → q ∈ affine n → p * q ∈ T → p * q ∈ affine n)
    (hnr : ∀ i : Fin k, N4.NonredundantAt C i)
    (hcost : k ≤ Module.finrank F₂ T - Module.finrank F₂ (affine n) + 1) :
    C.finalWire ≤ N4.quadraticANFSpace n := by
  by_cases hk : k = 0
  · subst k
    simpa [Circuit.finalWire] using N4.affine_le_quadraticANFSpace (m := n)
  · let i : Fin k := ⟨0, by omega⟩
    have hp : C.left i ∈ affine n := by simpa [i] using C.left_mem i
    have hq : C.right i ∈ affine n := by simpa [i] using C.right_mem i
    have hAffineDegree (p : ANF n) (hp : p ∈ affine n) : N4.DegreeLE 1 p :=
      fun t ht => N4.affine_coeff_zero_of_two_le hp t (by omega)
    have hQ : C.gate i ∈ N4.quadraticANFSpace n := by
      rw [C.gate_eq i]
      exact (hAffineDegree _ hp).mul (hAffineDegree _ hq)
    have hnT : C.gate i ∉ T := by
      intro ht
      have hpa := hprod _ _ hp hq (by simpa only [← C.gate_eq i] using ht)
      exact hnr i (by simpa [N4.circuitFlag, i] using (show C.gate i ∈ affine n from
        by simpa only [C.gate_eq i] using hpa))
    let S := T ⊔ Submodule.span F₂ {C.gate i}
    have hST : T ≤ S := le_sup_left
    have hSQ : S ≤ N4.quadraticANFSpace n :=
      sup_le hTQ (Submodule.span_le.mpr (by simpa using hQ))
    have hSW : S ≤ C.finalWire :=
      sup_le hTW (Submodule.span_le.mpr (by simpa using gate_mem_finalWire C i))
    have hu := C.quotientRank_add_outputRank_le S (N4.quadraticANFSpace n)
      (hA.trans hST) hSQ hSW
    have hdim : Module.finrank F₂ S = Module.finrank F₂ T + 1 :=
      Submodule.finrank_sup_span_singleton hnT
    rw [hdim] at hu
    have ha := Submodule.finrank_mono hA
    have hr : Module.finrank F₂ (C.finalWire.map (N4.quadraticANFSpace n).mkQ) = 0 := by omega
    have himage := Submodule.finrank_eq_zero.mp hr
    have hker : C.finalWire ≤ LinearMap.ker (N4.quadraticANFSpace n).mkQ := by
      intro p hp
      have hm := Submodule.mem_map_of_mem (f := (N4.quadraticANFSpace n).mkQ) hp
      rw [himage, Submodule.mem_bot] at hm
      exact LinearMap.mem_ker.mpr hm
    simpa only [Submodule.ker_mkQ] using hker

/-- Existence form of the one-spare transfer theorem. Pruning handles an
arbitrary input circuit, including redundant or zero ANDs. -/
theorem quadratic_transfer_one_spare {n k o : Nat} {f : Fin o → ANF n}
    (hC : HasCircuit f k) (T : Submodule F₂ (ANF n))
    (hT : T = affine n ⊔ Submodule.span F₂ (Set.range f))
    (hTQ : T ≤ N4.quadraticANFSpace n)
    (hprod : ∀ p q, p ∈ affine n → q ∈ affine n → p * q ∈ T → p * q ∈ affine n)
    (hcost : k ≤ Module.finrank F₂ T - Module.finrank F₂ (affine n) + 1) :
    ∃ r ≤ k, ∃ C : Circuit n r, C.Computes f ∧ C.finalWire ≤ N4.quadraticANFSpace n := by
  obtain ⟨r, C, hcomputes, hnr, hmin⟩ := exists_minimalCircuit_all_nonredundant hC
  have hrk := hmin k hC
  refine ⟨r, hrk, C, hcomputes, C.quadratic_of_one_spare_no_affine_product T ?_ hTQ ?_ hprod hnr
    (le_trans hrk hcost)⟩
  · rw [hT]
    exact le_sup_left
  · rw [hT]
    exact sup_le (affine_le_wireSpace C.gate) (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hcomputes i))

end

end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.Circuit.quadratic_of_one_spare_no_affine_product
#print axioms UnrestrictedBooleanMul.quadratic_transfer_one_spare
