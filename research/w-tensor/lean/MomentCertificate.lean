import ExtraBlocks

open scoped BigOperators
open MvPolynomial (C X)

namespace WTensor

noncomputable section

variable {K : Type*} [Field K] [Infinite K]
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  [DecidableEq S] [DecidableEq A] [DecidableEq B]

def hingePolynomial (D : WAtoms K S A B) (s : A) (j : S) : MvPolynomial S K :=
  X j * C (D.hinge s j false) + C (D.hinge s j true)

def poleDenominator (D : WAtoms K S A B) (j : S) (s : A) : MvPolynomial S K := by
  classical
  exact if D.hinge s j true = 0 then 1 else hingePolynomial D s j

def poleNumerator (D : WAtoms K S A B) (j : S) (s : A) :
    Matrix (FamilyIndex (some j) B) (FamilyIndex (some j) B) (MvPolynomial S K) :=
  fun i k => C (D.hinge s j true ^ 2 *
    (D.first s i.2 * D.second s k.2 * D.left s j false * D.right s j false)) *
      ∏ x : FamilyBit (some j), hingePolynomial D s x *
        C (D.left s x (i.1 x)) * C (D.right s x (k.1 x))

def clearedBlock (D : WAtoms K S A B) (j : S) :=
  clearPoleDenominators (poleDenominator D j) (poleNumerator D j)

omit [Infinite K] [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B] in
@[simp] theorem eval_hingePolynomial (D : WAtoms K S A B) (s : A) (j : S) (t : S → K) :
    MvPolynomial.eval t (hingePolynomial D s j) = hingeWeight (t j) (D.hinge s j) := by
  simp [hingePolynomial, hingeWeight]

omit [Infinite K] [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B] in
theorem hingePolynomial_ne_zero (D : WAtoms K S A B)
    (h : D.hinge s j false ≠ 0 ∨ D.hinge s j true ≠ 0) :
    hingePolynomial D s j ≠ 0 := by
  intro hz
  have htrue := congrArg (MvPolynomial.eval (fun _ : S => (0 : K))) hz
  have hfalse := congrArg (MvPolynomial.eval (fun _ : S => (1 : K))) hz
  simp only [eval_hingePolynomial, hingeWeight, zero_mul, zero_add, map_zero] at htrue
  simp only [eval_hingePolynomial, hingeWeight, one_mul, map_zero] at hfalse
  rcases h with h | h
  · exact h (by simpa [htrue] using hfalse)
  · exact h htrue

omit [Infinite K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem eval_poleNumerator (D : WAtoms K S A B) (j : S) (s : A) (t : S → K)
    (i k : FamilyIndex (some j) B) :
    MvPolynomial.eval t (poleNumerator D j s i k) =
      D.hinge s j true ^ 2 * extraTail D t j s i k := by
  simp [poleNumerator, extraTail, map_prod, mul_assoc]

omit [Infinite K] in
/-- Evaluation with the chosen reciprocal parameter zero exhibits a nonzero
    determinant of the cleared polynomial block. -/
theorem clearedBlock_det_ne_zero (D : WAtoms K S A B) (hD : D.MomentEquations) (j : S) :
    (clearedBlock D j).det ≠ 0 := by
  let t : S → K := fun x => if x = j then 0 else 1
  have tj : t j = 0 := by simp [t]
  have hp (s : A) : MvPolynomial.eval t (poleDenominator D j s) ≠ 0 := by
    by_cases hb : D.hinge s j true = 0 <;>
      simp [poleDenominator, hb, hingeWeight, tj]
  apply det_ne_zero_of_eval _ t
  unfold clearedBlock
  rw [eval_clearPoleDenominators _ _ _ hp]
  have he :
      (∑ a, (MvPolynomial.eval t (poleDenominator D j a))⁻¹ •
          (poleNumerator D j a).map (MvPolynomial.eval t)) =
        (basicBlock (g := some j) (B := B) t) := by
    rw [← extra_limit D hD t j]
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      eval_poleNumerator]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hb : D.hinge a j true = 0
    · simp [hb]
    · simp only [poleDenominator, if_neg hb, eval_hingePolynomial, hingeWeight, tj,
        zero_mul, zero_add, pow_two, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  rw [he, Matrix.det_smul]
  apply mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun s _ => hp s)))
  -- The basic block indexed by 'some j' omits j. Its only required parameters
  -- are 1 at this specialization. Replace t at the omitted coordinate.
  have hsame : basicBlock (g := some j) (B := B) t =
      basicBlock (g := some j) (B := B) (fun _ : S => (1 : K)) := by
    ext i k
    unfold basicBlock
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have h : x.val ≠ j := by simpa using x.property
    simp [t, h]
  rw [hsame]
  exact basicBlock_det_ne_zero _ (fun _ => one_ne_zero)

omit [Infinite K] in
theorem extraBlock_det_at_point (D : WAtoms K S A B) (t : S → K) (j : S)
    (hn : noPole D t)
    (hc : MvPolynomial.eval t (clearedBlock D j).det ≠ 0) :
    (extraBlock D t j).det ≠ 0 := by
  have hp (s : A) : MvPolynomial.eval t (poleDenominator D j s) ≠ 0 := by
    by_cases hb : D.hinge s j true = 0
    · simp [poleDenominator, hb]
    · simpa [poleDenominator, hb] using hn s j
  rw [(MvPolynomial.eval t).map_det] at hc
  change ((clearedBlock D j).map (MvPolynomial.eval t)).det ≠ 0 at hc
  rw [clearedBlock,
    eval_clearPoleDenominators _ _ _ hp] at hc
  have he :
      (∑ a, (MvPolynomial.eval t (poleDenominator D j a))⁻¹ •
          (poleNumerator D j a).map (MvPolynomial.eval t)) = extraBlock D t j := by
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      eval_poleNumerator, extraBlock]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hb : D.hinge a j true = 0
    · simp [hb]
    · simp [poleDenominator, hb, div_eq_mul_inv]
      ring
  rw [he, Matrix.det_smul] at hc
  exact (mul_ne_zero_iff.mp hc).2

theorem choose_gram_parameters (D : WAtoms K S A B) (hD : D.MomentEquations)
    (hz : ∀ a j, D.hinge a j false ≠ 0 ∨ D.hinge a j true ≠ 0) :
    ∃ t : S → K, (∀ j, t j ≠ 0) ∧ noPole D t ∧
      ∀ j, (extraBlock D t j).det ≠ 0 := by
  classical
  let p : S ⊕ ((A × S) ⊕ S) → MvPolynomial S K :=
    Sum.elim X (Sum.elim (fun x => hingePolynomial D x.1 x.2)
      (fun j => (clearedBlock D j).det))
  have hp (i : S ⊕ ((A × S) ⊕ S)) : p i ≠ 0 := by
    rcases i with j | (a | j)
    · exact MvPolynomial.X_ne_zero j
    · exact hingePolynomial_ne_zero D (hz a.1 a.2)
    · exact clearedBlock_det_ne_zero D hD j
  obtain ⟨t, ht⟩ := commonNonzeroEvaluation p hp
  have hu (j : S) : t j ≠ 0 := by simpa [p] using ht (.inl j)
  have hn : noPole D t := by
    intro a j
    simpa [p] using ht (.inr (.inl (a,j)))
  refine ⟨t,hu,hn,fun j => extraBlock_det_at_point D t j hn ?_⟩
  simpa [p] using ht (.inr (.inr j))

omit [Infinite K] [DecidableEq A] in
theorem gram_det (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (t_nonzero : ∀ j, u j ≠ 0) (hn : noPole D u)
    (he : ∀ j, (extraBlock D u j).det ≠ 0) :
    (D.gram u).det ≠ 0 := by
  classical
  let A : (g : Option S) → Matrix (FamilyIndex g B) (FamilyIndex g B) K
    | none => basicBlock u
    | some j => u j ^ 2 • extraBlock D u j
  have hA (g : Option S) : IsUnit (A g).det := by
    cases g with
    | none => exact isUnit_iff_ne_zero.mpr (basicBlock_det_ne_zero u t_nonzero)
    | some j =>
      apply isUnit_iff_ne_zero.mpr
      change (u j ^ 2 • extraBlock D u j).det ≠ 0
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (t_nonzero j))) (he j)
  have hG : D.gram u = Matrix.blockDiagonal' A := by
    ext i j
    obtain ⟨g,i⟩ := i
    obtain ⟨h,j⟩ := j
    by_cases heq : g = h
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq]
      cases g with
      | none => exact gram_basic D hD u hn i j
      | some x => exact gram_extra D hD u hn x i j
    · rw [Matrix.blockDiagonal'_apply_ne A i j heq]
      exact gram_distinct D hD u hn _ _ heq
  have hInv : D.gram u * Matrix.blockDiagonal' (fun g => (A g)⁻¹) = 1 := by
    rw [hG, ← Matrix.blockDiagonal'_mul]
    simp_rw [Matrix.mul_nonsing_inv _ (hA _)]
    exact Matrix.blockDiagonal'_one
  have hnz := congrArg Matrix.det hInv
  rw [Matrix.det_mul, Matrix.det_one] at hnz
  intro hz
  rw [hz, zero_mul] at hnz
  exact zero_ne_one hnz

/-- Every finite atom list obeying the W-product coefficient equations must
    have at least the number of basic plus single-extra tests. -/
theorem atom_count_lower (D : WAtoms K S A B) (hD : D.MomentEquations)
    (hz : ∀ a j, D.hinge a j false ≠ 0 ∨ D.hinge a j true ≠ 0) :
    Fintype.card (GramIndex S B) ≤ Fintype.card A := by
  obtain ⟨t,hu,hn,he⟩ := choose_gram_parameters D hD hz
  exact card_le_of_matrix_factorization _ _ _ rfl (gram_det D hD t hu hn he)

#print axioms atom_count_lower

end

end WTensor
