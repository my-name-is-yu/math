import FiberWeight
import QuadraticCodes
import TransferSchedule

namespace UnrestrictedBooleanMul.LocalTransfer

open N4

noncomputable section

private theorem mem_add_singleton {n : Nat} {U : Submodule F₂ (ANF n)} {h v : ANF n}
    (hv : v ∈ U ⊔ Submodule.span F₂ {h}) :
    ∃ u ∈ U, ∃ c : F₂, v = u + c • h := by
  obtain ⟨u, hu, z, hz, hv⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨u, hu, c, hv.symm.trans (congrArg (u + ·) hc.symm)⟩

private theorem correct_gate_of_light {n : Nat} (Old : Submodule F₂ (ANF n))
    (hOld : Old ≤ quadraticANFSpace n)
    {p q h : ANF n} (hp : p ∈ Old) (hq : q ∈ Old) (h₁ : (1 : ANF n) ∈ Old)
    (a b c : F₂) (hLight : 4 * truthWeight (eval h) < 2 ^ n)
    (hQuad : DegreeLE 2 ((p + a • h) * (q + b • h) + c • h)) :
    ∃ u v : ANF n, u ∈ affine n ∧ v ∈ affine n ∧
      (p + a • h) * (q + b • h) + c • h + u * v ∈ Old := by
  let E := evalLinearEquiv n
  let Q := quadraticANFSpace n
  let Good : ((Fin n → F₂) → F₂) → Prop :=
    fun f => ∃ u v : ANF n, u ∈ affine n ∧ v ∈ affine n ∧ f = E (u * v)
  have hcard : Fintype.card (Fin n → F₂) = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hGap : ∀ f ∈ Q.map E.toLinearMap,
      8 * truthWeight f < 3 * Fintype.card (Fin n → F₂) → Good f := by
    rintro f ⟨p, hp, rfl⟩ hw
    rw [hcard] at hw
    obtain ⟨u, v, hu, hv, he⟩ := factor_of_weight_lt_three_eighths hp hw
    exact ⟨u, v, hu, hv, congrArg E he⟩
  let z := (p + a • h) * (q + b • h) + c • h
  have hEval (x : Fin n → F₂) :
      E z x = (E p x + a * E h x) * (E q x + b * E h x) + c * E h x := by
    change eval z x = (eval p x + a * eval h x) * (eval q x + b * eval h x) + c * eval h x
    simp [z, eval_add', eval_mul', eval_smul']
  have heval := funext hEval
  have hQexpr : (fun x => (E p x + a * E h x) * (E q x + b * E h x) + c * E h x) ∈
      Q.map E.toLinearMap := by
    rw [← heval]
    exact Submodule.mem_map_of_mem hQuad
  have hone : (1 : (Fin n → F₂) → F₂) ∈ Old.map E.toLinearMap := by
    refine ⟨1, h₁, ?_⟩
    funext x
    exact eval_one' _
  obtain ⟨good, ⟨u, v, hu, hv, he⟩, hmem⟩ :=
    RankOneFiber.recover_with_light_high (Q.map E.toLinearMap) (Old.map E.toLinearMap)
      (Submodule.map_mono hOld) Good hGap (E p) (E q) (E h) a b c
      (Submodule.mem_map_of_mem hp) (Submodule.mem_map_of_mem hq) hone (by rw [hcard]; change 4 * truthWeight (eval h) < 2 ^ n; exact hLight)
      hQexpr
  rw [he, ← heval, ← map_add] at hmem
  rcases hmem with ⟨w, hw, hew⟩
  have he' : w = u * v + z := E.injective hew
  have hsum : u * v + z ∈ Old := he' ▸ hw
  rw [add_comm] at hsum
  exact ⟨u, v, hu, hv, hsum⟩

/-- Any all-quadratic circuit is equivalent to one layer of affine products
with the same cost and the same final wire space. -/
theorem flatten_quadratic_circuit {n k : Nat} (C : Circuit n k)
    (hC : C.finalWire ≤ quadraticANFSpace n) :
    ∃ p q : Fin k → ANF n, ∃ hp : ∀ i, p i ∈ affine n, ∃ hq : ∀ i, q i ∈ affine n,
      C.finalWire = (Circuit.ofAffineProducts p q hp hq).finalWire := by
  have hstep (i : Fin k) :
      ∃ p q, p ∈ affine n ∧ q ∈ affine n ∧ C.gate i + p * q ∈ wireSpace C.gate i.val := by
    have hQ := (wireSpace_mono i.isLt.le : wireSpace C.gate i.val ≤ C.finalWire).trans hC
    have hPos : 4 * truthWeight (eval (0 : ANF n)) < 2 ^ n := by
      have hPow : 0 < 2 ^ n := Nat.two_pow_pos n
      simpa [truthWeight, truthBit, eval_zero'] using hPow
    have hG : DegreeLE 2 (C.left i * C.right i) := by
      rw [← C.gate_eq i]
      exact hC (gate_mem_finalWire C i)
    obtain ⟨p,q,hp,hq,hprod⟩ := correct_gate_of_light _ hQ (C.left_mem i) (C.right_mem i)
      (affine_le_wireSpace _ (one_mem_affine n)) 0 0 0 hPos (by simpa using hG)
    refine ⟨p,q,hp,hq,?_⟩
    simpa only [zero_smul, add_zero, ← C.gate_eq i] using hprod
  classical
  choose p q hp hq hprod using hstep
  refine ⟨p, q, hp, hq, ?_⟩
  exact wireSpace_eq_of_steps C.gate (fun i => p i * q i) hprod k le_rfl

/-- A circuit whose wire space has just one possible high direction transfers
to a quadratic circuit of the same cost when that direction has a light
representative. The representative must be available by the first gate
having a nonquadratic output. -/
theorem transfer_with_light_high {n k : Nat} (C : Circuit n k)
    (first : Fin k) (h : ANF n)
    (hBefore : ∀ i : Fin k, i.val < first.val → DegreeLE 2 (C.gate i))
    (hFirst : h ∈ wireSpace C.gate (first.val + 1))
    (hNonquad : ¬ DegreeLE 2 h)
    (hFinal : C.finalWire ≤ quadraticANFSpace n ⊔ Submodule.span F₂ {h})
    (hLight : 4 * truthWeight (eval h) < 2 ^ n) :
    ∃ D : Circuit n k, D.finalWire = C.finalWire ⊓ quadraticANFSpace n := by
  classical
  let Q := quadraticANFSpace n
  have hg (i : Fin k) : ∃ c : F₂, C.gate i + c • h ∈ Q := by
    obtain ⟨u, hu, c, he⟩ := mem_add_singleton (hFinal (gate_mem_finalWire C i))
    exact ⟨c, by simpa [he, add_assoc, anf_add_self] using hu⟩
  choose high hhigh using hg
  let low (i : Fin k) := C.gate i + high i • h
  have hzero (i : Fin k) (hi : i.val < first.val) : high i = 0 := by
    by_contra hn
    have h1 := (f2_eq_zero_or_one (high i)).resolve_left hn
    have hsum := Q.add_mem (hhigh i) (hBefore i hi)
    apply hNonquad
    change h ∈ Q
    simpa [h1, add_assoc, add_comm, add_left_comm, anf_add_self] using hsum
  have hLowQ (j : Nat) : wireSpace low j ≤ Q := by
    apply sup_le affine_le_quadraticANFSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact hhigh i
  have hOrig (j : Nat) : wireSpace C.gate j ≤ wireSpace low j ⊔ Submodule.span F₂ {h} := by
    apply sup_le ((affine_le_wireSpace low).trans le_sup_left)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have h₁ : low i ∈ wireSpace low j ⊔ Submodule.span F₂ {h} :=
      Submodule.mem_sup_left (gate_mem_wireSpace low i hi)
    have h₂ : high i • h ∈ wireSpace low j ⊔ Submodule.span F₂ {h} :=
      Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    simpa [low, add_assoc, anf_add_self] using Submodule.add_mem _ h₁ h₂
  have hLowOrig (j : Nat) : wireSpace low j ≤ wireSpace C.gate j := by
    apply sup_le (affine_le_wireSpace _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases hb : i.val < first.val
    · simpa [low, hzero i hb] using gate_mem_wireSpace C.gate i hi
    · have hh : h ∈ wireSpace C.gate j := wireSpace_mono (by omega) hFirst
      exact Submodule.add_mem _ (gate_mem_wireSpace C.gate i hi) (Submodule.smul_mem _ _ hh)
  have hquad_part (j : Nat) : wireSpace C.gate j ⊓ Q = wireSpace low j := by
    refine le_antisymm ?_ (le_inf (hLowOrig j) (hLowQ j))
    intro p hp
    obtain ⟨u, hu, c, he⟩ := mem_add_singleton (hOrig j hp.1)
    have hc : c = 0 := by
      by_contra hn
      have h1 := (f2_eq_zero_or_one c).resolve_left hn
      have hsum := Q.add_mem hp.2 (hLowQ j hu)
      apply hNonquad
      change h ∈ Q
      simpa [he, h1, add_assoc, add_comm, add_left_comm, anf_add_self] using hsum
    simpa [he, hc] using hu
  have hs (i : Fin k) : ∃ u ∈ wireSpace low i.val, ∃ v ∈ wireSpace low i.val,
      low i + u * v ∈ wireSpace low i.val := by
    obtain ⟨p, hp, a, he₁⟩ := mem_add_singleton (hOrig _ (C.left_mem i))
    obtain ⟨q, hq, b, he₂⟩ := mem_add_singleton (hOrig _ (C.right_mem i))
    have hE : low i = (p + a • h) * (q + b • h) + high i • h := by
      rw [show low i = C.gate i + high i • h from rfl, C.gate_eq, he₁, he₂]
    obtain ⟨u, v, hu, hv, hz⟩ := correct_gate_of_light _ (hLowQ _) hp hq
      (affine_le_wireSpace _ (one_mem_affine n)) a b (high i) hLight (hE ▸ hhigh i)
    exact ⟨u, affine_le_wireSpace _ hu, v, affine_le_wireSpace _ hv, hE.symm ▸ hz⟩
  obtain ⟨D, hD, _⟩ := quadratic_schedule low hhigh hs
  exact ⟨D, hD.trans (hquad_part k).symm⟩

end

end UnrestrictedBooleanMul.LocalTransfer

#print axioms UnrestrictedBooleanMul.LocalTransfer.flatten_quadratic_circuit
#print axioms UnrestrictedBooleanMul.LocalTransfer.transfer_with_light_high
