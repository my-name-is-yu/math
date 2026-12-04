import LowDegree
import Pruning
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators
open Matrix MvPolynomial

namespace B5.General

variable {K : Type*} [Field K]
variable {s d n : ℕ} (b : Fin s → ℕ)

/-- Extend independent row forms to an invertible matrix in the positions
specified by a partition of the coordinates. -/
theorem extend_forms
    (q : Fin n ≃ Fin d ⊕ (Σ j : Fin s, Fin (b j)))
    (f : (Σ j : Fin s, Fin (b j)) → Fin n → K)
    (hf : LinearIndependent K f) :
    ∃ Q : Matrix (Fin n) (Fin n) K, Q.det ≠ 0 ∧
      ∀ j, Q (q.symm (.inr j)) = f j := by
  classical
  let B := Module.Basis.sumExtend hf
  let com := Module.Basis.sumExtendIndex hf
  have : Finite ((Σ j : Fin s, Fin (b j)) ⊕ com) := Module.Finite.finite_basis B
  have : Finite com := Finite.of_injective
    (Sum.inr : com → (Σ j : Fin s, Fin (b j)) ⊕ com) Sum.inr_injective
  let : Fintype com := Fintype.ofFinite com
  have hB := Module.finrank_eq_card_basis B
  have hq := Fintype.card_congr q
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum] at hB hq
  change n = Fintype.card (Σ j : Fin s, Fin (b j)) + Fintype.card com at hB
  have hc : Fintype.card (Fin d) = Fintype.card com := by
    simp only [Fintype.card_fin]
    omega
  let ec : Fin d ≃ com := Fintype.equivOfCardEq hc
  let e := (q.trans (Equiv.sumCongr ec (Equiv.refl _))).trans (Equiv.sumComm _ _)
  let D := B.reindex e.symm
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun i => D i
  have hli : LinearIndependent K (fun i => Q i) := D.linearIndependent
  refine ⟨Q, ?_, fun j => ?_⟩
  · exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli))
  · have he : e (q.symm (.inr j)) = .inl j := by simp [e]
    change D (q.symm (.inr j)) = f j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, he]
    simp [B, Module.Basis.sumExtend]
    rfl

variable [CharP K 2]

/-- Independent grouped forms suffice for a pruned evaluation. The hypothesis
requires vanishing when any selected group of forms is zero at a point. -/
theorem exists_pruned_covariance
    (q : Fin n ≃ Fin d ⊕ (Σ j : Fin s, Fin (b j)))
    (f : (Σ j : Fin s, Fin (b j)) → Fin n → K) (hf : LinearIndependent K f)
    (p : MvPolynomial (Fin n) K) (hp : p.totalDegree ≤ n)
    (vanish : ∀ x (j : Fin s), (∀ k : Fin (b j), dotProduct (f ⟨j, k⟩) x = 0) →
      eval x p = 0) :
    ∃ Q : Matrix (Fin n) (Fin n) K, Q.det ≠ 0 ∧
      (∀ j, Q (q.symm (.inr j)) = f j) ∧
      (∑ a : {a : Pruning.Blocks b d // Pruning.Allowed b a},
        eval (Q⁻¹ *ᵥ (fun i => boolValue K ((Pruning.layout b q).symm a.val i))) p) *
        Q.det = coeff (allOnes (Fin n)) p := by
  classical
  obtain ⟨Q, hn, hrow⟩ := extend_forms b q f hf
  refine ⟨Q, hn, hrow, ?_⟩
  let g (z : Pruning.Cube n) := eval (Q⁻¹ *ᵥ (fun i => boolValue K (z i))) p
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hn
  have hg (z : Pruning.Cube n) (j : Fin s)
      (hz : (Pruning.layout b q z).2 j = (fun _ => false)) : g z = 0 := by
    let v (i : Fin n) := boolValue K (z i)
    let x := Q⁻¹ *ᵥ v
    have hx : Q *ᵥ x = v := by
      rw [show x = Q⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    apply vanish x j
    intro k
    have hc := congrFun hx (q.symm (.inr ⟨j,k⟩))
    change dotProduct (Q (q.symm (.inr ⟨j,k⟩))) x = _ at hc
    rw [hrow] at hc
    rw [hc]
    have hb : z (q.symm (.inr ⟨j,k⟩)) = false := congrFun hz k
    simp [v, hb, boolValue]
  have hs := Pruning.restrict_sum b (Pruning.layout b q) g hg
  have cv := linear_covariance Q⁻¹ p hp
  change (∑ z, g z) = _ at cv
  rw [← hs, cv, mul_assoc, Matrix.det_nonsing_inv_mul_det _ hu, mul_one]

#print axioms extend_forms
#print axioms exists_pruned_covariance

end B5.General
