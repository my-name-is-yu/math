import UnrestrictedBooleanMul.N4.Degree
import UnrestrictedBooleanMul.N4.Flag

namespace UnrestrictedBooleanMul.LocalTransfer

open N4

noncomputable section

/-- Replacing a newly adjoined vector by itself plus a previously available
vector preserves the enlarged wire space. -/
private theorem same_extension {n : Nat} (W : Submodule F₂ (ANF n))
    {u v : ANF n} (h : u + v ∈ W) :
    W ⊔ Submodule.span F₂ {u} = W ⊔ Submodule.span F₂ {v} := by
  have hv (p q : ANF n) (hp : p + q ∈ W) :
      W ⊔ Submodule.span F₂ {p} ≤ W ⊔ Submodule.span F₂ {q} := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have h₁ : p + q ∈ W ⊔ Submodule.span F₂ {q} := Submodule.mem_sup_left hp
    have h₂ : q ∈ W ⊔ Submodule.span F₂ {q} :=
      Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have hsum : p + q + q ∈ W ⊔ Submodule.span F₂ {q} := Submodule.add_mem _ h₁ h₂
    rw [add_assoc, anf_add_self, add_zero] at hsum
    exact hsum
  exact le_antisymm (hv u v h) (hv v u (by simpa only [add_comm] using h))

/-- Adding products that agree modulo the previous direction span preserves
every prefix space. This lemma also applies to circuits of affine products. -/
theorem wireSpace_eq_of_steps {n k : Nat} (low gen : Fin k → ANF n)
    (hstep : ∀ i, low i + gen i ∈ wireSpace low i.val) :
    ∀ j ≤ k, wireSpace low j = wireSpace gen j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hj' : j < k := by omega
    rw [wireSpace_succ low hj', wireSpace_succ gen hj']
    rw [← ih (by omega)]
    exact same_extension _ (hstep ⟨j, hj'⟩)

/-- A sequence of quadratic directions can be scheduled by XOR–AND gates
when each direction is represented, modulo earlier quadratic wires, by one
product of available factors. Zero products are permitted as padding. -/
theorem quadratic_schedule {n k : Nat} (low : Fin k → ANF n)
    (hlow : ∀ i, DegreeLE 2 (low i))
    (hstep : ∀ i, ∃ p ∈ wireSpace low i.val, ∃ q ∈ wireSpace low i.val,
      low i + p * q ∈ wireSpace low i.val) :
    ∃ C : Circuit n k, C.finalWire = wireSpace low k ∧
      C.finalWire ≤ quadraticANFSpace n := by
  classical
  choose p hp q hq hprod using hstep
  let product (i : Fin k) : ANF n := p i * q i
  have hspace := wireSpace_eq_of_steps low product hprod
  let C : Circuit n k :=
    { gate := product
      left := p
      right := q
      left_mem := fun i => hspace i.val i.isLt.le ▸ hp i
      right_mem := fun i => hspace i.val i.isLt.le ▸ hq i
      gate_eq := fun _ => rfl }
  have hfinal : C.finalWire = wireSpace low k := (hspace k le_rfl).symm
  refine ⟨C, hfinal, ?_⟩
  rw [hfinal]
  apply sup_le affine_le_quadraticANFSpace
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact hlow i

end

end UnrestrictedBooleanMul.LocalTransfer

#print axioms UnrestrictedBooleanMul.LocalTransfer.quadratic_schedule
