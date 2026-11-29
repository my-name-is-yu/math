import MomentGram

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  [DecidableEq S] [DecidableEq B]

def extraTail (D : WAtoms K S A B) (u : S → K) (j : S) (s : A)
    (i k : FamilyIndex (some j) B) : K :=
  D.first s i.2 * D.second s k.2 * D.left s j false * D.right s j false *
    ∏ x : FamilyBit (some j), hingeWeight (u x) (D.hinge s x) *
      D.left s x (i.1 x) * D.right s x (k.1 x)

def extraBlock (D : WAtoms K S A B) (u : S → K) (j : S) :
    Matrix (FamilyIndex (some j) B) (FamilyIndex (some j) B) K :=
  fun i k => ∑ s, (D.hinge s j true ^ 2 / hingeWeight (u j) (D.hinge s j)) *
    extraTail D u j s i k

def noPole (D : WAtoms K S A B) (u : S → K) :=
  ∀ s j, hingeWeight (u j) (D.hinge s j) ≠ 0

omit [Fintype B] in
theorem gram_extra (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (hu : noPole D u) (j : S) (i k : FamilyIndex (some j) B) :
    D.gram u ⟨some j,i⟩ ⟨some j,k⟩ = (u j ^ 2 • extraBlock D u j) i k := by
  classical
  let P : S → WBits → K :=
    fun x => weightPoly (u x) (familyTest i.1 x) (familyTest k.1 x)
  have hz : targetTest (P j) = 0 := by
    simp [P, targetTest, W_pair_moment]
  have hm : (∑ s, D.first s i.2 * D.second s k.2 * ∏ x, D.pairEval s x (P x)) = 0 := by
    rw [linear_moment D hD, Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  rw [gram_entry]
  have he (s : A) :
      (∏ x, hingeWeight (u x) (D.hinge s x) *
          testedVector (u x) (D.hinge s x) (D.left s x) (familyTest i.1 x) *
          testedVector (u x) (D.hinge s x) (D.right s x) (familyTest k.1 x)) =
        (∏ x, D.pairEval s x (P x)) +
          poleTerm (u j) (D.left s j) (D.right s j) (D.hinge s j) *
            ∏ x : FamilyBit (some j), hingeWeight (u x) (D.hinge s x) *
              D.left s x (i.1 x) * D.right s x (k.1 x) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    rw [atom_pair_expansion _ _ _ _ _ _ (hu s j)]
    simp only [familyTest_extra, and_self, if_true]
    have hrest :
        (∏ x : {x : S // x ≠ j}, D.pairEval s x (P x)) =
          ∏ x : FamilyBit (some j), hingeWeight (u x) (D.hinge s x) *
              D.left s x (i.1 x) * D.right s x (k.1 x) := by
      let e : {x : S // x ≠ j} ≃ FamilyBit (some j) :=
        Equiv.subtypeEquivRight (by intro x; simp)
      apply Fintype.prod_equiv e
      intro x
      change D.pairEval s x (P x) = _
      simp [WAtoms.pairEval, WAtoms.node, P, familyTest, e, Equiv.subtypeEquivRight, x.property, atom_basic_moment]
    have hleft :
        (∏ x : {x : S // x ≠ j}, hingeWeight (u x) (D.hinge s x) *
          testedVector (u x) (D.hinge s x) (D.left s x) (familyTest i.1 x) *
          testedVector (u x) (D.hinge s x) (D.right s x) (familyTest k.1 x)) =
          ∏ x : FamilyBit (some j), hingeWeight (u x) (D.hinge s x) *
              D.left s x (i.1 x) * D.right s x (k.1 x) := by
      let e : {x : S // x ≠ j} ≃ FamilyBit (some j) :=
        Equiv.subtypeEquivRight (by intro x; simp)
      apply Fintype.prod_equiv e
      intro x
      simp [familyTest, testedVector, e, Equiv.subtypeEquivRight, x.property]
    rw [hrest, hleft]
    simp [WAtoms.pairEval, WAtoms.node, P, add_mul]
  simp_rw [he, mul_add, Finset.sum_add_distrib, hm, zero_add]
  simp only [Matrix.smul_apply, smul_eq_mul, extraBlock, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [poleTerm, extraTail]
  ring

def hingeAnchor (bits : WBits) : K := if bits = (false, false, true) then 1 else 0

omit [Fintype B] in
/-- The exact value after reciprocal specialization follows from coefficient
    comparison at the original tensor. -/
theorem extra_limit (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (j : S) :
    (fun i k => ∑ s, D.hinge s j true * extraTail D u j s i k) =
      (basicBlock (g := some j) (B := B) u) := by
  classical
  ext i k
  let P : S → WBits → K := fun x =>
    if h : x = j then hingeAnchor
    else weightPoly (u x) (some (i.1 ⟨x, by simpa using h⟩)) (some (k.1 ⟨x, by simpa using h⟩))
  have ha (s : A) : D.pairEval s j (P j) =
      D.left s j false * D.right s j false * D.hinge s j true := by
    simp [P, WAtoms.pairEval, hingeAnchor, WAtoms.node, localCoordinate]
  have ht : targetTest (P j) = 1 := by simp [P, targetTest, hingeAnchor, wEntry]
  have hknown := linear_moment D hD i.2 k.2 P
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ht, one_mul] at hknown
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (fun x => D.pairEval _ x (P x)) j, ha] at hknown
  let e : {x : S // x ≠ j} ≃ FamilyBit (some j) :=
    Equiv.subtypeEquivRight (by intro x; simp)
  have he :
      (∏ x : {x : S // x ≠ j}, targetTest (P x)) =
        ∏ x : FamilyBit (some j), localBasic (u x) (i.1 x) (k.1 x) := by
    apply Fintype.prod_equiv e
    intro x
    simp [P, targetTest, W_pair_moment, e, Equiv.subtypeEquivRight, x.property]
  rw [he] at hknown
  unfold basicBlock
  rw [← hknown]
  apply Finset.sum_congr rfl
  intro s hs
  have hp : (∏ x : {x : S // x ≠ j}, D.pairEval s x (P x)) =
      ∏ x : FamilyBit (some j), hingeWeight (u x) (D.hinge s x) *
          D.left s x (i.1 x) * D.right s x (k.1 x) := by
    apply Fintype.prod_equiv e
    intro x
    simp [P, WAtoms.pairEval, WAtoms.node, e, Equiv.subtypeEquivRight, x.property, atom_basic_moment]
  rw [hp, extraTail]
  ring

#print axioms gram_extra
#print axioms extra_limit

end WTensor
