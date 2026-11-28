import BinaryProduct

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryBlock

noncomputable section

variable {K : Type*} [Field K]

/-- Degree k refers to homogeneous degree; after dehomogenizing the polynomial
    may have smaller degree, as happens at a root at infinity. -/
def Apolar (b : BinaryBlock K) (k : ℕ) (g : K[X]) : Prop :=
  ∀ Q : K[X], Q.natDegree+k ≤ b.degree → b.value (g*Q) = 0

structure ApolarChart (b : BinaryBlock K) where
  g : K[X]
  monic : g.Monic
  exactDegree : g.natDegree = b.n+1
  apolar : b.Apolar (b.n+1) g
  minimal : ∀ P : K[X], P.natDegree ≤ b.n → b.Apolar b.n P → P = 0
  repeated : 0 < b.hinges → ∃ a : K, (X-C a)^2 ∣ g

def coefficientsPoly {c : ℕ} (v : Fin c → K) := ∑ i, C (v i) * X^i.val

theorem coefficientsPoly_coeff {c : ℕ} (v : Fin c → K) (i : Fin c) :
    (coefficientsPoly v).coeff i = v i := by
  simp only [coefficientsPoly,finset_sum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial]
  change (∑ j : Fin c, if j.val = i.val then v j else 0) = v i
  simpa only [Fin.val_inj, Finset.mem_univ, if_true] using (Finset.sum_ite_eq' (s := Finset.univ) i v)

theorem coefficientsPoly_degree {n : ℕ} (v : Fin (n+1) → K) :
    (coefficientsPoly v).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [coefficientsPoly,finset_sum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem coefficientsPoly_repr (P : K[X]) {n : ℕ} (hn : P.natDegree ≤ n) :
    coefficientsPoly (fun i : Fin (n+1) => P.coeff i) = P := by
  simp only [coefficientsPoly,C_mul_X_pow_eq_monomial]
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' _ (by omega)).symm

theorem moment_sum (b : BinaryBlock K) {c : ℕ} (v : Fin c → K) (p : K[X]) :
    b.value (coefficientsPoly v * p) = ∑ i, v i * b.value (X^i.val * p) := by
  simp [coefficientsPoly,Finset.sum_mul,mul_assoc,← smul_eq_C_mul,map_smul]

theorem apolar_of_monomials (b : BinaryBlock K) (k : ℕ) (P : K[X])
    (h : ∀ j, j+k ≤ b.degree → b.value (P*X^j) = 0) : b.Apolar k P := by
  intro Q hQ
  rw [mul_comm, ← coefficientsPoly_repr Q (le_refl _) , moment_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm (X^i.val),h _ (by omega),mul_zero]

/-- The monic relation and its minimality force the basic minor to be
    nonsingular. Every test in the hypotheses fits in the actual degree. -/
theorem ApolarChart.hankel_det {b : BinaryBlock K} (A : b.ApolarChart) : b.hankel.det ≠ 0 := by
  let c := b.n+1
  let m := fun j : ℕ => b.value (X^j)
  let v : Fin c → K := fun i => A.g.coeff i
  have repr : coefficientsPoly v + X^c = A.g := by
    have hh := coefficientsPoly_repr A.g (le_of_eq A.exactDegree)
    unfold coefficientsPoly at hh
    rw [Fin.sum_univ_castSucc] at hh
    simpa [v,c,← A.exactDegree,A.monic.coeff_natDegree] using hh
  have rec (j : ℕ) (hj : j+c ≤ b.degree) :
      m (j+c) = ∑ i : Fin c, -v i * m (j+i) := by
    have z := A.apolar (X^j) (by simpa [c] using hj)
    rw [← repr, add_mul, map_add,moment_sum] at z
    simp only [neg_mul, Finset.sum_neg_distrib]
    apply eq_neg_of_add_eq_zero_left
    simpa [m,←pow_add, add_comm] using z
  have hmin (v : Fin c → K)
      (hz : ∀ j, j+c ≤ b.degree+1 → ∑ i : Fin c, m (j+i) * v i = 0) : v = 0 := by
    have z := A.minimal (coefficientsPoly v) (coefficientsPoly_degree v) <|
      apolar_of_monomials _ _ _ fun j hj => by
        rw [moment_sum]
        simpa [m,←pow_add,Nat.add_comm,mul_comm] using hz j (by dsimp [c];omega)
    funext i
    simpa [coefficientsPoly_coeff] using congrArg (fun P : K[X] => P.coeff i) z
  simpa [hankel,m,c,pow_add] using minimal_recurrence_hankel m (fun i => -v i) rec hmin

/-- An active block supplies its row and a column detecting the shifted row
    directly from a double factor of the apolar polynomial. -/
def ApolarChart.rows {b : BinaryBlock K} (A : b.ApolarChart) : b.RowData := by
  classical
  apply Classical.choice
  by_cases hh : 0 < b.hinges
  · obtain ⟨a,Q,heq⟩ := A.repeated hh
    have hq : Q ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at heq
      exact A.monic.ne_zero heq
    let n : K[X] := X-C a
    have hn : n ≠ 0 := X_sub_C_ne_zero a
    have hdeg : 2 + Q.natDegree = b.n+1 := by
      rw [← A.exactDegree, heq, natDegree_mul (pow_ne_zero _ hn) hq, natDegree_pow,
        natDegree_X_sub_C]
    have hd : (n*Q).natDegree ≤ b.n := by
      rw [natDegree_mul hn hq,natDegree_X_sub_C]
      omega
    let w : b.Side → K := fun i => (n*Q).coeff i
    have hrepr : coefficientsPoly w = n*Q := coefficientsPoly_repr _ hd
    have hit : ∃ j : b.Side, b.value (n*Q*X^j.val) ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      push_neg at hno
      have hmul : b.hankel.mulVec w = 0 := by
        funext j
        have h := hno j
        rw [← hrepr, moment_sum] at h
        simpa [Matrix.mulVec,dotProduct,hankel,mul_comm] using h
      have hw := Matrix.eq_zero_of_mulVec_eq_zero A.hankel_det hmul
      have bad : n*Q=0 := by rw [← hrepr, hw]; simp [coefficientsPoly]
      exact mul_ne_zero hn hq bad
    choose j hj using hit
    exact ⟨⟨a,Q,j,A.hankel_det,fun _ => by omega,
      fun _ P hp => by rw [← heq]; exact A.apolar P hp,fun _ => hj⟩⟩
  · exact ⟨⟨0,0,0,A.hankel_det,fun h => (hh h).elim, fun h => (hh h).elim,
      fun h => (hh h).elim⟩⟩

/-- Chartwise ordinary rank bound for genuine binary coefficient tensors,
    with minimal apolar polynomials as input. -/
theorem ordinaryRank_binary_product_chart {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Infinite K] (bs : I → BinaryBlock K) (cert : ∀ i, (bs i).ApolarChart)
    [Nonempty ((i : I) × (bs i).Slot)] :
    (∏ i, ((bs i).n+1)) +
      ∑ i, (bs i).hinges * ∏ j : {j : I // j ≠ i}, ((bs j).n+1) ≤ ordinaryRank (productTensor bs) := by
  apply (ordinaryRankAtLeast_iff _ _).mp
  have h := binary_product_budget bs fun i => (cert i).rows
  simpa [Hinge,Fintype.sum_sigma] using h

#print axioms ApolarChart.hankel_det
#print axioms ordinaryRank_binary_product_chart

end
end WTensor.BinaryBlock
