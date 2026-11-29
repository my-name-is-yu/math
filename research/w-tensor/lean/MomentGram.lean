import MomentContractions
import PolynomialPole
import Mathlib.Data.Matrix.Block

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  [DecidableEq S] [DecidableEq B]

abbrev FamilyBit (g : Option S) := {j : S // some j ≠ g}
abbrev FamilyIndex (g : Option S) (B : Type*) := (FamilyBit g → Bool) × B
abbrev GramIndex (S B : Type*) := Σ g : Option S, FamilyIndex g B

def familyTest {g : Option S} (i : FamilyBit g → Bool) (j : S) : LocalTest :=
  if h : some j = g then none else some (i ⟨j, h⟩)

omit [Fintype S] in
@[simp] theorem familyTest_none (i : FamilyBit (none : Option S) → Bool) (j : S) :
    familyTest i j = some (i ⟨j, by simp⟩) := by
  simp [familyTest]

omit [Fintype S] in
@[simp] theorem familyTest_extra (j : S) (i : FamilyBit (some j) → Bool) :
    familyTest i j = none := by
  simp [familyTest]

omit [Fintype S] in
theorem familyTest_eq_none {g : Option S} (i : FamilyBit g → Bool) (j : S) :
    familyTest i j = none ↔ some j = g := by
  unfold familyTest
  split <;> simp_all

def WAtoms.leftMatrix (D : WAtoms K S A B) (u : S → K) : Matrix (GramIndex S B) A K :=
  fun i s => D.first s i.2.2 * ∏ j, testedVector (u j) (D.hinge s j) (D.left s j)
    (familyTest i.2.1 j)

def WAtoms.rightMatrix (D : WAtoms K S A B) (u : S → K) : Matrix A (GramIndex S B) K :=
  fun s i => D.second s i.2.2 * ∏ j,
    hingeWeight (u j) (D.hinge s j) *
      testedVector (u j) (D.hinge s j) (D.right s j) (familyTest i.2.1 j)

def WAtoms.gram (D : WAtoms K S A B) (u : S → K) : Matrix (GramIndex S B) (GramIndex S B) K :=
  D.leftMatrix u * D.rightMatrix u

omit [Fintype B] [DecidableEq B] in
theorem gram_entry (D : WAtoms K S A B) (u : S → K) (i j : GramIndex S B) :
    D.gram u i j =
      ∑ s, D.first s i.2.2 * D.second s j.2.2 *
        ∏ x, hingeWeight (u x) (D.hinge s x) *
          testedVector (u x) (D.hinge s x) (D.left s x) (familyTest i.2.1 x) *
          testedVector (u x) (D.hinge s x) (D.right s x) (familyTest j.2.1 x) := by
  rw [WAtoms.gram, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro s hs
  unfold WAtoms.leftMatrix WAtoms.rightMatrix
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  ring

omit [Fintype B] in
theorem gram_of_no_common_extra (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (hu : ∀ s j, hingeWeight (u j) (D.hinge s j) ≠ 0)
    (i j : GramIndex S B) (h : ∀ x, ¬(some x = i.1 ∧ some x = j.1)) :
    D.gram u i j = scalarIdentity i.2.2 j.2.2 *
        ∏ x, targetTest (weightPoly (u x) (familyTest i.2.1 x) (familyTest j.2.1 x)) := by
  rw [gram_entry]
  have hs : ∀ s, ∀ x : S,
      hingeWeight (u x) (D.hinge s x) *
          testedVector (u x) (D.hinge s x) (D.left s x) (familyTest i.2.1 x) *
          testedVector (u x) (D.hinge s x) (D.right s x) (familyTest j.2.1 x) =
        D.pairEval s x (weightPoly (u x) (familyTest i.2.1 x) (familyTest j.2.1 x)) := by
    intro s x
    have hh : ¬ (familyTest i.2.1 x = none ∧ familyTest j.2.1 x = none) :=
      fun hh => h x ⟨(familyTest_eq_none _ _).mp hh.1, (familyTest_eq_none _ _).mp hh.2⟩
    rw [atom_pair_expansion _ _ _ _ _ _ (hu s x), if_neg hh, add_zero]
    rfl
  simp_rw [hs]
  apply linear_moment D hD

def basicBlock {g : Option S} (u : S → K) : Matrix (FamilyIndex g B) (FamilyIndex g B) K :=
  fun i j => scalarIdentity i.2 j.2 * ∏ x : FamilyBit g, localBasic (u x) (i.1 x) (j.1 x)

omit [Fintype B] in
theorem gram_basic (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (hu : ∀ s j, hingeWeight (u j) (D.hinge s j) ≠ 0)
    (i j : FamilyIndex (none : Option S) B) :
    D.gram u ⟨none, i⟩ ⟨none, j⟩ = basicBlock u i j := by
  rw [gram_of_no_common_extra D hD u hu _ _ (by simp)]
  simp_rw [familyTest_none, targetTest, W_pair_moment]
  change scalarIdentity i.2 j.2 * _ = scalarIdentity i.2 j.2 * _
  congr 1
  exact (Fintype.prod_equiv
    (Equiv.subtypeUnivEquiv (fun x : S => (show (some x : Option S) ≠ none by simp)))
    _ _ (by intro x; rfl)).symm

omit [Fintype B] in
theorem gram_distinct (D : WAtoms K S A B) (hD : D.MomentEquations)
    (u : S → K) (hu : ∀ s j, hingeWeight (u j) (D.hinge s j) ≠ 0)
    (i j : GramIndex S B) (h : i.1 ≠ j.1) :
    D.gram u i j = 0 := by
  classical
  rw [gram_of_no_common_extra D hD u hu i j (fun _ hh => h (hh.1.symm.trans hh.2))]
  have he : ∃ x : S, some x = i.1 ∨ some x = j.1 := by
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    cases a with
    | some x => exact ⟨x, Or.inl rfl⟩
    | none =>
      cases b with
      | none => exact (h rfl).elim
      | some x => exact ⟨x, Or.inr rfl⟩
  obtain ⟨x, hx⟩ := he
  have hz : targetTest (weightPoly (u x) (familyTest i.2.1 x) (familyTest j.2.1 x)) = 0 := by
    unfold targetTest
    rw [W_pair_moment]
    rcases hx with hx | hx
    · rw [(familyTest_eq_none i.2.1 x).mpr hx]
    · rw [(familyTest_eq_none j.2.1 x).mpr hx]
      cases familyTest i.2.1 x <;> rfl
  rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, mul_zero]

def localBasicInverse (u : K) (x y : Bool) : K :=
  match x, y with
  | false, false => 0
  | true, false | false, true => u⁻¹
  | true, true => -(u ^ 2)⁻¹

theorem localBasic_mul_inverse (u : K) (hu : u ≠ 0) (a b : Bool) :
    (∑ c, localBasic u a c * localBasicInverse u c b) =
      scalarIdentity a b := by
  cases a <;> cases b <;>
    simp [Fintype.sum_bool, localBasic, localBasicInverse, scalarIdentity, hu]
  field_simp [hu]
  ring

def basicBlockInverse {g : Option S} (u : S → K) :
    Matrix (FamilyIndex g B) (FamilyIndex g B) K :=
  fun i j => scalarIdentity i.2 j.2 * ∏ x : FamilyBit g,
    localBasicInverse (u x) (i.1 x) (j.1 x)

/-- The product of the basic pairings and the spectator identity has an
    explicit right inverse, including when there are no basic slots. -/
theorem basicBlock_mul_inverse {g : Option S} (u : S → K)
    (hu : ∀ j, u j ≠ 0) :
    (basicBlock (g := g) (B := B) u) * basicBlockInverse u = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [basicBlock, basicBlockInverse]
  have hsplit : ∀ v : FamilyBit g → Bool, ∀ b : B,
      (scalarIdentity i.2 b * ∏ x : FamilyBit g, localBasic (u x) (i.1 x) (v x)) *
      (scalarIdentity b j.2 * ∏ x : FamilyBit g, localBasicInverse (u x) (v x) (j.1 x)) =
      (scalarIdentity i.2 b * scalarIdentity b j.2) *
        ∏ x : FamilyBit g, localBasic (u x) (i.1 x) (v x) *
          localBasicInverse (u x) (v x) (j.1 x) := by
    intro v b
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hsplit, ← Finset.sum_mul]
  have hId : (∑ b : B, scalarIdentity i.2 b * scalarIdentity b j.2) =
      (scalarIdentity i.2 j.2 : K) := by
    simp [scalarIdentity]
  rw [hId, ← Finset.mul_sum, ← Fintype.prod_sum (fun (x : FamilyBit g) (b : Bool) =>
    localBasic (u x) (i.1 x) b * localBasicInverse (u x) b (j.1 x))]
  simp_rw [localBasic_mul_inverse _ (hu _)]
  change scalarIdentity i.2 j.2 * (∏ x : FamilyBit g, scalarIdentity (i.1 x) (j.1 x)) =
    (1 : Matrix (FamilyIndex g B) (FamilyIndex g B) K) i j
  rcases i with ⟨a,c⟩
  rcases j with ⟨b,d⟩
  by_cases hab : a = b
  · subst b
    simp [scalarIdentity, Matrix.one_apply]
  · have hdiff : ∃ x, a x ≠ b x := by
      by_contra! he
      exact hab (funext he)
    obtain ⟨x, hx⟩ := hdiff
    have hz : (∏ x : FamilyBit g, scalarIdentity (a x) (b x) : K) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simp [scalarIdentity, hx])
    rw [hz, mul_zero]
    simp [Matrix.one_apply, hab]

theorem basicBlock_det_ne_zero {g : Option S} (u : S → K) (hu : ∀ j, u j ≠ 0) :
    (basicBlock (g := g) (B := B) u).det ≠ 0 := by
  have h := congrArg Matrix.det (basicBlock_mul_inverse (g := g) (B := B) u hu)
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

#print axioms basicBlock_det_ne_zero

#print axioms gram_basic
#print axioms gram_distinct

end WTensor
