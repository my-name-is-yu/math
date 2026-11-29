import UnrestrictedBooleanMul.N4.SemanticQuadratic
import QuadraticWeight

/-! The semantic bridge below generalizes the beginning of Morse's
N4/SemanticQuadratic.lean from eight inputs to an arbitrary input count.
Upstream copyright (c) 2026 Gregory Morse, MIT, see LICENSE-MORSE. -/

namespace UnrestrictedBooleanMul.LocalTransfer

open N4

noncomputable section
variable {n : Nat}

def codeAffine (a : AffineCode n) : ANF n :=
  a.constantCoeff • (1 : ANF n) + ∑ i, a.linearCoeff i • X i

theorem codeAffine_mem (a : AffineCode n) :
    codeAffine a ∈ affine n := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (one_mem_affine n)
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (X_mem_affine i)

@[simp] theorem eval_codeAffine (a : AffineCode n)
    (x : Fin n → F₂) :
    UnrestrictedBooleanMul.eval (codeAffine a) x = a.eval x := by
  rw [AffineCode.eval_eq_coeff_formula]
  have hsum : UnrestrictedBooleanMul.eval
      (∑ i, a.linearCoeff i • X i) x =
        ∑ i, a.linearCoeff i * x i := by
    rw [eval_eq_evalHom, map_sum]
    simp_rw [map_smul, ← eval_eq_evalHom, eval_X]
    rfl
  simp [codeAffine, eval_add', eval_smul', hsum]

def QuadraticSemantic (p : ANF n) : Prop :=
  ∃ q : QuadraticCode n, ∀ x, q.eval x = eval p x

def quadraticSemanticSpace : Submodule F₂ (ANF n) where
  carrier := {p | QuadraticSemantic p}
  zero_mem' := by
    refine ⟨QuadraticCode.zero n, ?_⟩
    intro x
    simp
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a.add b, ?_⟩
    intro x
    simp [ha, hb, eval_add']
  smul_mem' := by
    rintro k p ⟨q, hq⟩
    refine ⟨q.smul k, ?_⟩
    intro x
    simp [hq, eval_smul']

theorem affine_monomial_semantic (i : Fin n) :
    X i ∈ quadraticSemanticSpace := by
  let a := AffineCode.ofCoeffs n 0 (fun j => if j = i then 1 else 0)
  refine ⟨a.toQuadratic, ?_⟩
  intro x
  simp [a, eval_X]

theorem one_semantic : (1 : ANF n) ∈ quadraticSemanticSpace := by
  let a := AffineCode.ofCoeffs n 1 (fun _ => 0)
  refine ⟨a.toQuadratic, ?_⟩
  intro x
  simp [a, eval_one']

theorem quadratic_monomial_semantic (i j : Fin n) :
    X i * X j ∈ quadraticSemanticSpace := by
  let a := AffineCode.ofCoeffs n 0 (fun k => if k = i then 1 else 0)
  let b := AffineCode.ofCoeffs n 0 (fun k => if k = j then 1 else 0)
  refine ⟨QuadraticCode.mulAffine a b, ?_⟩
  intro x
  simp [a, b, eval_mul', eval_X]

def lowReconstruct (p : ANF n) : ANF n :=
  ∑ s : Monomial n,
    if s.vars.card ≤ 2 then p.coeff s • monomial s.vars else 0

set_option maxRecDepth 4000 in
theorem lowReconstruct_eq {p : ANF n} (hp : DegreeLE 2 p) :
    lowReconstruct p = p := by
  apply MonoidAlgebra.coeff_injective
  ext t
  simp only [lowReconstruct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  change (∑ c : Monomial n,
    (if c.vars.card ≤ 2 then p.coeff c • monomial c.vars else 0).coeff t) =
      p.coeff t
  rw [Finset.sum_eq_single t]
  · by_cases ht : t.vars.card ≤ 2
    · have hself : (monomial t.vars : ANF n).coeff t = 1 := by
        rw [show t = ⟨t.vars⟩ by cases t; rfl]
        simp
      simp [ht, hself]
    · have hpt : p.coeff t = 0 := hp t (by omega)
      simp [ht, hpt]
  · intro c _hc hct
    have hvars : c.vars ≠ t.vars := by
      intro h
      apply hct
      exact Monomial.ext h
    have hcoeff : (monomial c.vars : ANF n).coeff t = 0 := by
      rw [show t = ⟨t.vars⟩ by cases t; rfl]
      simp [hvars]
    split_ifs
    · change p.coeff c * (monomial c.vars : ANF n).coeff t = 0
      rw [hcoeff, mul_zero]
    · simp
  · simp

theorem monomial_semantic_of_card_le_two (s : Monomial n)
    (hs : s.vars.card ≤ 2) :
    monomial s.vars ∈ quadraticSemanticSpace := by
  interval_cases hcard : s.vars.card
  · have hs0 : s.vars = ∅ := Finset.card_eq_zero.mp hcard
    rw [hs0]
    have hmono : (monomial ∅ : ANF n) = 1 := by
      rw [monomial, MonoidAlgebra.one_def]
      congr 1
    rw [hmono]
    exact one_semantic
  · rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
    rw [hi]
    exact affine_monomial_semantic i
  · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, hsij⟩
    rw [hsij]
    simpa [X] using quadratic_monomial_semantic i j

theorem quadratic_semantic_of_degreeLE {p : ANF n} (hp : DegreeLE 2 p) :
    p ∈ quadraticSemanticSpace := by
  rw [← lowReconstruct_eq hp]
  apply Submodule.sum_mem
  intro s _
  split_ifs with hs
  · exact Submodule.smul_mem _ _ (monomial_semantic_of_card_le_two s hs)
  · exact Submodule.zero_mem _

/-- Semantic Boolean quadratics below the 3/8 weight threshold are a single
product of free affine forms, in every number of inputs. -/
theorem factor_of_weight_lt_three_eighths {p : ANF n} (hp : DegreeLE 2 p)
    (hw : 8 * truthWeight (eval p) < 3 * 2 ^ n) :
    ∃ a b : ANF n, a ∈ affine n ∧ b ∈ affine n ∧ p = a * b := by
  obtain ⟨q, hq⟩ := quadratic_semantic_of_degreeLE hp
  rw [← funext hq] at hw
  obtain ⟨a, b, hab⟩ := q.factor_of_weight_lt_three_eighths hw
  refine ⟨codeAffine a, codeAffine b, codeAffine_mem a, codeAffine_mem b, ?_⟩
  apply (evalLinearEquiv n).injective
  funext x
  change eval p x = eval (codeAffine a * codeAffine b) x
  rw [eval_mul', eval_codeAffine, eval_codeAffine, ← hab, hq]

end

end UnrestrictedBooleanMul.LocalTransfer

#print axioms UnrestrictedBooleanMul.LocalTransfer.factor_of_weight_lt_three_eighths
