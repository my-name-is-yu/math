import BinaryApolarity
import Mathlib.Algebra.Polynomial.Reverse

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryBlock
noncomputable section
variable {K : Type*} [Field K]

/-- Translation followed by reversal homogenized to degree k. -/
def forward (u : K) (k : ℕ) (p : K[X]) := reflect k (p.comp (X+C u))

/-- Inverse action on polynomial tests. The tensor is transformed by precomposition. -/
def back (u : K) (k : ℕ) : K[X] →ₗ[K] K[X] where
  toFun p := (reflect k p).comp (X-C u)
  map_add' p q := by rw [reflect_add,add_comp]
  map_smul' a p := by simp [smul_eq_C_mul,reflect_C_mul,mul_comp]

private theorem invol (k : ℕ) (P : K[X]) : reflect k (reflect k P) = P := by
  ext
  simp

theorem back_forward (u : K) (k : ℕ) (p : K[X]) : back u k (forward u k p) = p := by
  change (reflect k (reflect k _)).comp _ = p
  rw [invol,comp_assoc]
  simp [add_comp,sub_comp]

theorem forward_back (u : K) (k : ℕ) (p : K[X]) : forward u k (back u k p) = p := by
  change reflect k (((reflect k p).comp _).comp _) = p
  rw [comp_assoc]
  simp [add_comp,sub_comp,invol]

private theorem reflect_bound {k : ℕ} {p : K[X]} (h : p.natDegree ≤ k) :
    (reflect k p).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reflect,revAt_eq_self_of_lt hj]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem forward_bound {u : K} {k : ℕ} {p : K[X]} (h : p.natDegree ≤ k) :
    (forward u k p).natDegree ≤ k := by
  apply reflect_bound
  simpa [natDegree_comp] using h

theorem back_bound {u : K} {k : ℕ} {p : K[X]} (h : p.natDegree ≤ k) :
    (back u k p).natDegree ≤ k := by
  change ((reflect k p).comp (X-C u)).natDegree ≤ k
  simpa [natDegree_comp] using reflect_bound h

theorem forward_mul (u : K) {k l : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ l) :
    forward u (k+l) (p*q) = forward u k p * forward u l q := by
  unfold forward
  rw [mul_comp,reflect_mul _ _ (by simpa [natDegree_comp] using hp)
    (by simpa [natDegree_comp] using hq)]

theorem back_mul (u : K) {k l : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ l) :
    back u (k+l) (p*q) = back u k p * back u l q := by
  change (reflect (k+l) (p*q)).comp _ = _
  rw [reflect_mul p q hp hq,mul_comp]
  rfl

theorem forward_top (u : K) (k : ℕ) (p : K[X]) :
    (forward u k p).coeff k = p.eval u := by
  simp [forward,coeff_zero_eq_eval_zero,eval_comp]

/-- Minimal apolar relations transform contragrediently, including those
    with a root at infinity in the original affine chart. -/
theorem apolar_change (u : K) (d k : ℕ) (hk : k ≤ d) (v : K[X] →ₗ[K] K)
    (p : K[X]) (hp : p.natDegree ≤ k) :
    (∀ q : K[X], q.natDegree+k ≤ d → v (p*q)=0) ↔
      ∀ q : K[X], q.natDegree+k ≤ d → (v.comp (back u d)) (forward u k p*q)=0 := by
  have de : k + (d-k) = d := by omega
  constructor
  · intro H q hq
    have hq' : q.natDegree ≤ d-k := by omega
    have h := back_mul u (forward_bound (u := u) hp) hq'
    rw [de,back_forward] at h
    change v (back u d (forward u k p*q)) = 0
    rw [h]
    exact H _ (by have := back_bound (u := u) hq'; omega)
  · intro H q hq
    have hq' : q.natDegree ≤ d-k := by omega
    have h := forward_mul u hp hq'
    rw [de] at h
    have z := H _ (show (forward u (d-k) q).natDegree+k ≤ d by
      have := forward_bound (u := u) hq'; omega)
    change v (back u d (forward u k p * forward u (d-k) q))=0 at z
    rwa [← h,back_forward] at z

/-- The inverse change acts individually on each of a form's ordinary slots. -/
theorem back_prod_bits {J : Type*} [Fintype J] (u : K) (bits : J → Bool) :
    back u (Fintype.card J) (∏ j, bitPower (bits j)) =
      ∏ j, back u 1 (bitPower (bits j)) := by
  classical
  have bound (j : J) : (bitPower (K := K) (bits j)).natDegree ≤ 1 := by
    cases bits j <;> simp [bitPower]
  have claim (s : Finset J) :
      back u s.card (∏ j ∈ s, bitPower (bits j)) = ∏ j ∈ s, back u 1 (bitPower (bits j)) := by
    induction s using Finset.induction_on with
    | empty => simp [back,reflect_one]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_not_mem hi,Finset.prod_insert hi,Finset.prod_insert hi,
        Nat.add_comm,back_mul u (bound i),ih]
      calc
        _ ≤ ∑ j ∈ s, (bitPower (K := K) (bits j)).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ => bound j
        _ = _ := by simp
  exact claim Finset.univ

theorem bits_degree {J : Type*} [Fintype J] (p : J → Bool) :
    (∏ j, bitPower (K := K) (p j)).natDegree ≤ Fintype.card J := by
  calc
    _ ≤ ∑ j, (bitPower (K := K) (p j)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j : J, 1 := Finset.sum_le_sum fun j _ => by cases p j <;> simp [bitPower]
    _ = _ := by simp

theorem forward_prod_bits {J : Type*} [Fintype J] (u : K) (bits : J → Bool) :
    forward u (Fintype.card J) (∏ j, bitPower (bits j)) =
      ∏ j, forward u 1 (bitPower (bits j)) := by
  classical
  have bound (j : J) : (bitPower (K := K) (bits j)).natDegree ≤ 1 := by
    cases bits j <;> simp [bitPower]
  have claim (s : Finset J) :
      forward u s.card (∏ j ∈ s, bitPower (bits j)) = ∏ j ∈ s, forward u 1 (bitPower (bits j)) := by
    induction s using Finset.induction_on with
    | empty => simp [forward,reflect_one]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_not_mem hi,Finset.prod_insert hi,Finset.prod_insert hi,
        Nat.add_comm,forward_mul u (bound i),ih]
      calc
        _ ≤ ∑ j ∈ s, (bitPower (K := K) (bits j)).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ => bound j
        _ = _ := by simp
  exact claim Finset.univ

def changeEntry (u : K) (y x : Bool) : K :=
  if y then (if x then 0 else 1) else (if x then 1 else -u)

theorem local_change {J : Type*} [Fintype J] [DecidableEq J] (u : K) (v : K[X] →ₗ[K] K)
    (p : J → Bool) :
    v (back u (Fintype.card J) (∏ j, bitPower (p j))) =
      ∑ x : J → Bool, (∏ j, changeEntry u (p j) (x j)) * v (∏ j, bitPower (x j)) := by
  classical
  have one (y : Bool) : back u 1 (bitPower y) =
      ∑ x : Bool, C (changeEntry u y x) * bitPower x := by
    cases y <;> simp [back,bitPower,changeEntry,Fintype.sum_bool,reflect_one]
    ring
  rw [back_prod_bits]
  simp_rw [one]
  rw [Fintype.prod_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,← map_prod,← smul_eq_C_mul,map_smul]
  rfl

/-- Apply one binary coordinate change in each mode, possibly using different
    changes for different forms. The new decomposition has the same atom labels. -/
theorem product_change {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (v : I → K[X] →ₗ[K] K) (u : I → K)
    {r : ℕ} (h : HasOrdinaryDecomposition (Basis := fun _ : Sigma J => Bool)
      (fun p => ∏ i, v i (∏ j, bitPower (p ⟨i,j⟩))) r) :
    HasOrdinaryDecomposition (Basis := fun _ : Sigma J => Bool)
      (fun p => ∏ i, v i (back (u i) (Fintype.card (J i)) (∏ j, bitPower (p ⟨i,j⟩)))) r := by
  classical
  obtain ⟨f,hf⟩ := h
  refine ⟨fun s m y => ∑ x, changeEntry (u m.1) y x * f s m x, fun p => ?_⟩
  simp_rw [local_change]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]
  have eqn (x : ∀ i, J i → Bool) : (∏ i, v i (∏ j, bitPower (x i j))) =
      ∑ s, ∏ m : Sigma J, f s m (x m.1 m.2) := hf fun m => x m.1 m.2
  simp_rw [eqn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [Fintype.prod_sigma (f := fun m : Sigma J => ∑ x, changeEntry (u m.1) (p m) x * f s m x)]
  simp_rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.prod_mul_distrib,Fintype.prod_sigma]

end
end WTensor.BinaryBlock
