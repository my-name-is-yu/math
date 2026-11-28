import UnrestrictedBooleanMul.CircuitPruning
import UnrestrictedBooleanMul.N4.Target

namespace UnrestrictedBooleanMul

noncomputable section

/-- Retain the original final wire space while removing redundant gates. -/
private theorem Circuit.compressFinalWire {m r : Nat} (C : Circuit m r) :
    ∃ k, ∃ D : Circuit m k, D.finalWire = C.finalWire ∧
      (∀ i : Fin k, N4.NonredundantAt D i) := by
  classical
  induction r with
  | zero => exact ⟨0, C, rfl, fun i => Fin.elim0 i⟩
  | succ r ih =>
    by_cases h : ∀ i : Fin (r + 1), N4.NonredundantAt C i
    · exact ⟨r + 1, C, rfl, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hred : C.gate i ∈ wireSpace C.gate i.val := by
        simpa [N4.NonredundantAt, N4.circuitFlag] using hi
      obtain ⟨k, D, hD, hnr⟩ := ih (C.eraseGate i hred)
      have hle : (C.eraseGate i hred).finalWire ≤ C.finalWire := by
        rw [Circuit.finalWire_eq]
        apply sup_le (affine_le_wireSpace C.gate)
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact gate_mem_finalWire C (i.succAbove j)
      exact ⟨k, D, hD.trans (le_antisymm hle (C.finalWire_le_eraseGate i hred)), hnr⟩

private theorem map_wireSpace_le {m n r j : Nat} (g : Fin r → ANF m)
    (σ : ANF m →ₐ[F₂] ANF n) (hσ : ∀ p ∈ affine m, σ p ∈ affine n) :
    (wireSpace g j).map σ.toLinearMap ≤ wireSpace (fun i => σ (g i)) j := by
  rw [wireSpace, Submodule.map_sup, Submodule.map_span]
  apply sup_le
  · rintro _ ⟨p, hp, rfl⟩
    exact affine_le_wireSpace _ (hσ p hp)
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact gate_mem_wireSpace _ i hi

/-- Substitute affine functions throughout the actual gate history. -/
private def Circuit.restrictAffine {m n r : Nat} (C : Circuit m r)
    (σ : ANF m →ₐ[F₂] ANF n) (hσ : ∀ p ∈ affine m, σ p ∈ affine n) :
    Circuit n r where
  gate i := σ (C.gate i)
  left i := σ (C.left i)
  right i := σ (C.right i)
  left_mem i := map_wireSpace_le C.gate σ hσ ⟨_, C.left_mem i, rfl⟩
  right_mem i := map_wireSpace_le C.gate σ hσ ⟨_, C.right_mem i, rfl⟩
  gate_eq i := by rw [C.gate_eq i, map_mul]

/-- Every direction in `K` becomes affine after the substitution. If the
restricted outputs require at least `lower` ANDs, their original circuit
requires `lower` plus the dimension of `K` modulo the original affine space.
`K` may contain sums of gates of arbitrary degree. -/
theorem Circuit.gate_bound_of_affine_restriction {m n r o lower : Nat}
    {C : Circuit m r} {target : Fin o → ANF m} (hC : C.Computes target)
    (σ : ANF m →ₐ[F₂] ANF n) (hσ : ∀ p ∈ affine m, σ p ∈ affine n)
    (K : Submodule F₂ (ANF m)) (hAK : affine m ≤ K) (hKW : K ≤ C.finalWire)
    (hK : ∀ p ∈ K, σ p ∈ affine n)
    (hLower : ∀ k, HasCircuit (fun i => σ (target i)) k → lower ≤ k) :
    lower + (Module.finrank F₂ K - Module.finrank F₂ (affine m)) ≤ r := by
  let E := C.restrictAffine σ hσ
  obtain ⟨k, D, hD, hnr⟩ := E.compressFinalWire
  have hComputes : D.Computes (fun i => σ (target i)) := by
    intro i
    change σ (target i) ∈ D.finalWire
    rw [hD]
    exact map_wireSpace_le C.gate σ hσ ⟨_, hC i, rfl⟩
  have hlower := hLower k ⟨⟨D, hComputes⟩⟩
  let P := (affine n).mkQ
  let L := P.comp σ.toLinearMap
  have hAker : affine m ≤ LinearMap.ker L := by
    intro p hp
    exact (Submodule.Quotient.mk_eq_zero _).2 (hσ p hp)
  have hPker : affine n ≤ LinearMap.ker P := by
    rw [Submodule.ker_mkQ]
  have hMap : C.finalWire.map L = D.finalWire.map P := by
    rw [hD, C.map_finalWire_eq_span L hAker, E.map_finalWire_eq_span P hPker]
    rfl
  have hDdim := N4.circuitFlag_finrank D (j := k) le_rfl (fun i _ => hnr i)
  change Module.finrank F₂ D.finalWire = Module.finrank F₂ (affine n) + k at hDdim
  have hDA : affine n ≤ D.finalWire := affine_le_wireSpace D.gate
  have hDrank := (P.domRestrict D.finalWire).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hDA).finrank_eq,
    hDdim] at hDrank
  have hKker : K.comap C.finalWire.subtype ≤ LinearMap.ker (L.domRestrict C.finalWire) := by
    intro p hp
    exact (Submodule.Quotient.mk_eq_zero _).2 (hK p hp)
  have hKdim := Submodule.finrank_mono hKker
  rw [(Submodule.comapSubtypeEquivOfLe hKW).finrank_eq] at hKdim
  have hCrank := (L.domRestrict C.finalWire).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hMap] at hCrank
  have hCdim := N4.finalWire_finrank_le_affine_add C
  have hAdim := Submodule.finrank_mono hAK
  omega

end

end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.Circuit.gate_bound_of_affine_restriction
