import OrdinaryRank
import PolynomialPole
import Mathlib.Data.Matrix.Block

open scoped BigOperators
open MvPolynomial (C X)

namespace WTensor

noncomputable section

/-- A single weighted Gram argument with arbitrarily many hinge modes. The basic
    rows have index B and the additional rows at hinge h have index E h. -/
structure HingeTests (K S A B : Type*) (E : S → Type*) where
  zeroBit : A → S → K
  oneBit : A → S → K
  basic : B → A → K
  anchor : ∀ h, E h → A → K
  shifted : ∀ h, E h → A → K
  right : B ⊕ Sigma E → A → K

namespace HingeTests

variable {K S A B : Type*} {E : S → Type*} [Field K]
  [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] [DecidableEq B]
  [∀ h, Fintype (E h)] [∀ h, DecidableEq (E h)]

variable (D : HingeTests K S A B E)

def weight (t : S → K) (s : A) (h : S) :=
  (1-t h)*D.zeroBit s h + t h*D.oneBit s h

def tail (t : S → K) (s : A) (h : S) :=
  ∏ k ∈ Finset.univ.erase h, D.weight t s k

def moment (u y : A → K) (h : S) (t : S → K) (z : A → K) :=
  ∑ s, u s * y s * z s * D.tail t s h

def basicMatrix (t : S → K) : Matrix B B K := fun i j =>
  ∑ s, D.basic i s * (D.right (.inl j) s * ∏ k, D.weight t s k)

def anchorMatrix (h : S) : Matrix (E h) (E h) K := fun i j =>
  D.moment (D.anchor h i) (D.right (.inr ⟨h,j⟩)) h 0 (fun s => D.oneBit s h)

/-- Linear slice identities on the original atoms. The right tests include
    the columns used by every other family. -/
structure Identities : Prop where
  move : ∀ h i j t,
    D.moment (D.anchor h i) (D.right j) h t (fun s => D.oneBit s h) =
    D.moment (D.shifted h i) (D.right j) h t (fun s => D.zeroBit s h)
  kill : ∀ h i j t,
    D.moment (D.shifted h i) (D.right j) h t (fun s => D.oneBit s h) = 0
  basic_det : (D.basicMatrix 0).det ≠ 0
  anchor_det : ∀ h, (D.anchorMatrix h).det ≠ 0

def pole (t : S → K) (h : S) : Matrix (E h) (E h) K := fun i j =>
  ∑ s, D.anchor h i s * D.right (.inr ⟨h,j⟩) s *
    (D.oneBit s h ^ 2 / D.weight t s h) * D.tail t s h

def regular (t : S → K) : Prop := ∀ s h, D.oneBit s h ≠ 0 → D.weight t s h ≠ 0

private def weightPoly (s : A) (h : S) : MvPolynomial S K :=
  (1-X h)*C (D.zeroBit s h) + X h*C (D.oneBit s h)

private def denom (h : S) (s : A) : MvPolynomial S K := by
  classical
  exact if D.oneBit s h = 0 then 1 else D.weightPoly s h

private def basicPoly : Matrix B B (MvPolynomial S K) := fun i j =>
  ∑ s, C (D.basic i s) * (C (D.right (.inl j) s) * ∏ k, D.weightPoly s k)

private def numerator (h : S) (s : A) : Matrix (E h) (E h) (MvPolynomial S K) := fun i j =>
  C (D.anchor h i s * D.right (.inr ⟨h,j⟩) s * D.oneBit s h ^ 2) *
    ∏ k ∈ Finset.univ.erase h, D.weightPoly s k

private def cleared [DecidableEq A] (h : S) := clearPoleDenominators (D.denom h) (D.numerator h)

omit [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype A]
  [∀ h, Fintype (E h)] [∀ h, DecidableEq (E h)] in
@[simp] private theorem eval_weightPoly (t : S → K) (s : A) (h : S) :
    MvPolynomial.eval t (D.weightPoly s h) = D.weight t s h := by
  simp [weightPoly, weight]

omit [DecidableEq S] [DecidableEq B] [Fintype B] [∀ h, Fintype (E h)] [∀ h, DecidableEq (E h)] in
private theorem eval_basicPoly (t : S → K) :
    D.basicPoly.map (MvPolynomial.eval t) = D.basicMatrix t := by
  ext i j
  simp [basicPoly,basicMatrix]

omit [Fintype B] [DecidableEq B] [∀ h, Fintype (E h)] [∀ h, DecidableEq (E h)] in
private theorem eval_cleared [DecidableEq A] (h : S) (t : S → K)
    (hs : ∀ s, MvPolynomial.eval t (D.denom h s) ≠ 0) :
    (D.cleared h).map (MvPolynomial.eval t) =
      (∏ s, MvPolynomial.eval t (D.denom h s)) • D.pole t h := by
  rw [cleared, eval_clearPoleDenominators _ _ _ hs]
  congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, pole]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hb : D.oneBit s h = 0
  · simp [numerator,denom,hb]
  · simp [numerator,denom,hb,tail,div_eq_mul_inv]
    ring

omit [Fintype A] [Fintype B] [DecidableEq B] [∀ h, Fintype (E h)]
  [∀ h, DecidableEq (E h)] in
private theorem tail_update (t : S → K) (v : K) (s : A) (h : S) :
    D.tail (Function.update t h v) s h = D.tail t s h := by
  apply Finset.prod_congr rfl
  intro k hk
  simp [weight, Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype B] [DecidableEq B] [∀ h, Fintype (E h)] [∀ h, DecidableEq (E h)] in
private theorem anchor_pole (h : S) :
    D.pole (Function.update 0 h 1) h = D.anchorMatrix h := by
  ext i j
  simp only [pole, anchorMatrix, moment, tail_update]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hb : D.oneBit s h = 0 <;> simp [weight, hb, sq, mul_div_assoc]

theorem common_parameters [Infinite K] (ok : D.Identities) :
    ∃ t : S → K, D.regular t ∧ (D.basicMatrix t).det ≠ 0 ∧
      ∀ h, 1-t h ≠ 0 ∧ (D.pole t h).det ≠ 0 := by
  classical
  let p : Unit ⊕ (S ⊕ ((S × A) ⊕ S)) → MvPolynomial S K :=
    Sum.elim (fun _ => D.basicPoly.det) (Sum.elim (fun h => 1-X h)
      (Sum.elim (fun ha => D.denom ha.1 ha.2) (fun h => (D.cleared h).det)))
  have hs (h : S) (s : A) : MvPolynomial.eval (Function.update 0 h 1) (D.denom h s) ≠ 0 := by
    by_cases hb : D.oneBit s h = 0 <;> simp [denom, weight,hb]
  have nz (i) : p i ≠ 0 := by
    rcases i with _ | (h | (⟨h,s⟩ | h))
    · apply det_ne_zero_of_eval _ 0
      rw [eval_basicPoly]
      exact ok.basic_det
    · intro z
      have := congrArg (MvPolynomial.eval (0 : S → K)) z
      simp [p] at this
    · intro z
      exact hs h s (by rw [show D.denom h s = 0 from z, map_zero])
    · apply det_ne_zero_of_eval _ (Function.update 0 h 1)
      rw [eval_cleared _ _ _ (hs h), anchor_pole, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun s _ => hs h s))
        (ok.anchor_det h)
  obtain ⟨t, ht⟩ := commonNonzeroEvaluation p nz
  have den (h : S) (s : A) : MvPolynomial.eval t (D.denom h s) ≠ 0 :=
    ht (.inr (.inr (.inl (h,s))))
  refine ⟨t, fun s h hb => by simpa [denom,hb] using den h s, ?_, fun h => ⟨?_,?_⟩⟩
  · have h := ht (.inl ())
    change MvPolynomial.eval t D.basicPoly.det ≠ 0 at h
    rw [(MvPolynomial.eval t).map_det] at h
    simpa only [RingHom.mapMatrix_apply, eval_basicPoly] using h
  · simpa [p] using ht (.inr (.inl h))
  · have hc := ht (.inr (.inr (.inr h)))
    change MvPolynomial.eval t (D.cleared h).det ≠ 0 at hc
    rw [(MvPolynomial.eval t).map_det] at hc
    change ((D.cleared h).map (MvPolynomial.eval t)).det ≠ 0 at hc
    rw [eval_cleared _ _ _ (den h), Matrix.det_smul] at hc
    exact (mul_ne_zero_iff.mp hc).2

abbrev Index (B : Type*) {S : Type*} (E : S → Type*) := B ⊕ Sigma E

private def leftMatrix (t : S → K) : Matrix (Index B E) A K
  | .inl i, s => D.basic i s
  | .inr ⟨h,i⟩, s =>
      (1-t h)*(D.oneBit s h / D.weight t s h)*D.anchor h i s - D.shifted h i s

private def columnTime (t : S → K) : Index B E → S → K
  | .inl _ => t
  | .inr ⟨h,_⟩ => Function.update t h 1

private def rightMatrix (t : S → K) : Matrix A (Index B E) K := fun s j =>
  D.right j s * ∏ k, D.weight (columnTime t j) s k

private def gram (t : S → K) := D.leftMatrix t * D.rightMatrix t

private theorem gram_off (ok : D.Identities) (t : S → K) (ht : D.regular t)
    (h : S) (i : E h) (j : Index B E) (he : columnTime t j h = t h) :
    D.gram t (.inr ⟨h,i⟩) j = 0 := by
  let v := columnTime t j
  let u := D.anchor h i
  let d := D.shifted h i
  let y := D.right j
  have eq : D.gram t (.inr ⟨h,i⟩) j =
      (1-t h)*(D.moment u y h v (fun s => D.oneBit s h) -
               D.moment d y h v (fun s => D.zeroBit s h)) -
      t h*D.moment d y h v (fun s => D.oneBit s h) := by
    rw [gram, Matrix.mul_apply]
    simp only [moment, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    change ((1-t h)*(D.oneBit s h / D.weight t s h)*u s - d s) *
      (y s * ∏ k, D.weight v s k) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    have hw : D.weight v s h = D.weight t s h := by dsimp [v,weight]; rw [he]
    have hc : (D.oneBit s h / D.weight t s h) * D.weight t s h = D.oneBit s h := by
      by_cases hb : D.oneBit s h = 0
      · simp [hb]
      · exact div_mul_cancel₀ _ (ht s h hb)
    rw [hw]
    change _ = (1-t h)*(u s * y s * D.oneBit s h * D.tail v s h) -
      (1-t h)*(d s * y s * D.zeroBit s h * D.tail v s h) -
      t h*(d s * y s * D.oneBit s h * D.tail v s h)
    generalize D.oneBit s h / D.weight t s h = z at hc ⊢
    dsimp [tail]
    rw [show D.weight t s h = (1-t h)*D.zeroBit s h + t h*D.oneBit s h from rfl] at hc ⊢
    linear_combination (1-t h)*u s*y s*
      (∏ k ∈ Finset.univ.erase h, D.weight v s k) * hc
  rw [eq, ok.move h i j v, ok.kill h i j v]
  ring

private theorem gram_diag (ok : D.Identities) (t : S → K) (h : S) (i j : E h) :
    D.gram t (.inr ⟨h,i⟩) (.inr ⟨h,j⟩) = (1-t h)*D.pole t h i j := by
  have hk := ok.kill h i (.inr ⟨h,j⟩) t
  rw [gram, Matrix.mul_apply]
  let col : Index B E := .inr ⟨h,j⟩
  have e (s : A) : D.rightMatrix t s col = D.right col s * (D.oneBit s h * D.tail t s h) := by
    unfold rightMatrix
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    change D.right col s * (D.weight (Function.update t h 1) s h *
      D.tail (Function.update t h 1) s h) = _
    simp [weight,tail_update]
  change (∑ s, D.leftMatrix t (.inr ⟨h,i⟩) s * D.rightMatrix t s col) = _
  simp_rw [e]
  unfold pole
  rw [Finset.mul_sum]
  conv_rhs => rw [← sub_zero (∑ _, _), ← hk]
  unfold moment
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  dsimp [leftMatrix,col]
  ring

/-- Right column elimination clears the last basic/extra rectangle and
    preserves the original atom index. -/
theorem block_gram_certificate [Infinite K] (ok : D.Identities) :
    ∃ (t : S → K) (L : Matrix (Index B E) A K) (R : Matrix A (Index B E) K),
      D.regular t ∧ (D.basicMatrix t).det ≠ 0 ∧
      (∀ h, 1-t h ≠ 0 ∧ (D.pole t h).det ≠ 0) ∧
      L * R = Matrix.fromBlocks (D.basicMatrix t) 0 0
        (Matrix.blockDiagonal' fun h => (1-t h) • D.pole t h) := by
  classical
  obtain ⟨t,ht,hb,he⟩ := D.common_parameters ok
  let P := D.basicMatrix t
  let Q : Matrix B (Sigma E) K := fun i j => D.gram t (.inl i) (.inr j)
  let F : Matrix (Sigma E) (Sigma E) K := Matrix.blockDiagonal' fun h => (1-t h) • D.pole t h
  have raw : D.gram t = Matrix.fromBlocks P Q 0 F := by
    ext i j
    rcases i with a | ⟨h,a⟩ <;> rcases j with b | ⟨k,b⟩
    · rfl
    · rfl
    · exact D.gram_off ok t ht h a (.inl b) rfl
    · change D.gram t (.inr ⟨h,a⟩) (.inr ⟨k,b⟩) = F ⟨h,a⟩ ⟨k,b⟩
      by_cases e : h = k
      · subst k
        rw [show F ⟨h,a⟩ ⟨h,b⟩ = _ from Matrix.blockDiagonal'_apply_eq _ _ _ _]
        exact D.gram_diag ok t h a b
      · rw [show F ⟨h,a⟩ ⟨k,b⟩ = 0 from Matrix.blockDiagonal'_apply_ne _ _ _ e]
        exact D.gram_off ok t ht h a _ (Function.update_of_ne e _ _)
  let C' : Matrix (Index B E) (Index B E) K :=
    Matrix.fromBlocks 1 (-(P⁻¹ * Q)) 0 1
  refine ⟨t,D.leftMatrix t,D.rightMatrix t * C',ht,hb,he,?_⟩
  rw [← Matrix.mul_assoc, ← gram, raw, show C' = _ from rfl, Matrix.fromBlocks_multiply]
  have inv := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hb)
  simp [← Matrix.mul_assoc, inv, P, F]

theorem atom_budget [Infinite K] (ok : D.Identities) :
    Fintype.card B + ∑ h, Fintype.card (E h) ≤ Fintype.card A := by
  classical
  obtain ⟨t,L,R,_,hb,he,hfac⟩ := D.block_gram_certificate ok
  let M := fun h => (1-t h) • D.pole t h
  have hu (h : S) : IsUnit (M h).det := by
    dsimp only [M]
    rw [Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (he h).1) (he h).2)
  have hi : (Matrix.blockDiagonal' M).det ≠ 0 := by
    have e : Matrix.blockDiagonal' M * Matrix.blockDiagonal' (fun h => (M h)⁻¹) = 1 := by
      rw [← Matrix.blockDiagonal'_mul]
      simp_rw [Matrix.mul_nonsing_inv _ (hu _)]
      exact Matrix.blockDiagonal'_one
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hn : (L*R).det ≠ 0 := by
    rw [hfac, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hb hi
  simpa [Index, Fintype.card_sigma] using card_le_of_matrix_factorization (L*R) L R rfl hn

#print axioms common_parameters
#print axioms block_gram_certificate
#print axioms atom_budget

end HingeTests
end
end WTensor
