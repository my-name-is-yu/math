import BinaryPresentation
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
variable {K : Type u} [Field K]

def pencilObserver (p : Pencil K) (m : ℕ → K) : AdjoinRoot p.equation →ₗ[K[X]] K[X] :=
  p.basis.constr K[X] (fun j => C (m j.val))

/-- If the same row annihilates both parts of the pencil recurrence through
    order n-1, all its first 2n+1 moments are constant in the base parameter. -/
theorem constant_pencil_moments (p : Pencil K) (m : ℕ → K)
    (recurrence : ∀ h < p.n, (∑ j, p.a j * C (m (j.val+h)))=C (m (p.dim+h))) :
    ∀ k ≤ 2*p.n, pencilObserver p m (AdjoinRoot.root p.equation^k)=C (m k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases low : k < p.dim
    · let i : Fin p.dim := ⟨k,low⟩
      rw [show AdjoinRoot.root p.equation^k = p.basis i from (p.basis_pow i).symm]
      exact Basis.constr_basis ..
    · let h := k-p.dim
      have eq : k=p.dim+h := by dsimp [h];omega
      have small : h < p.n := by have := eq;dsimp [Pencil.dim] at this low;omega
      rw [eq,pow_add,p.root_power,Finset.sum_mul,map_sum]
      convert recurrence h small using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc,map_smul,p.basis_pow,← pow_add]
      have less : i.val+h < k := by rw [eq];exact Nat.add_lt_add_right i.isLt h
      rw [ih _ less (by omega)]
      rfl

/-- A monic polynomial is its leading power plus its vector of lower
    coefficients. This identity also covers the case n=0. -/
theorem monic_split_coefficients {n : ℕ} {g : K[X]} (gm : g.Monic) (dg : g.natDegree=n+1) :
    g=X^(n+1) + BinaryBlock.coefficientsPoly (fun j : Fin (n+1) => g.coeff j) := by
  apply Polynomial.ext
  intro j
  rw [coeff_add,coeff_X_pow]
  by_cases h : j<n+1
  · rw [if_neg (by omega),zero_add]
    exact (BinaryBlock.coefficientsPoly_coeff (fun i : Fin (n+1) => g.coeff i) ⟨j,h⟩).symm
  · have zz := coeff_eq_zero_of_natDegree_lt (p := BinaryBlock.coefficientsPoly (fun j : Fin (n+1) => g.coeff j))
       (show _<j from (BinaryBlock.coefficientsPoly_degree _).trans_lt (by omega))
    rw [zz,add_zero]
    by_cases e : j=n+1
    · rw [if_pos e,e,← dg];exact gm.coeff_natDegree
    · rw [if_neg e];exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The two apolar equations for the original coefficients provide the
    constant row. No separability or location of roots is assumed. -/
theorem stable_apolar_row (b : AffineBlock K) (moment : K[X] →ₗ[K] K)
    (annG : ∀ h < b.n, moment (b.L*b.g*X^h)=0)
    (annQ : ∀ h < b.n, moment (b.L*b.q*X^h)=0) :
    let m := fun k => moment (b.L*X^k)
    ∀ k ≤ 2*b.n, pencilObserver b.pencil m (AdjoinRoot.root b.pencil.equation^k)=C (m k) := by
  dsimp only
  apply constant_pencil_moments b.pencil (fun k => moment (b.L*X^k))
  intro h hh
  let m := fun k => moment (b.L*X^k)
  have coeffs (v : Fin (b.n+1) → K) :
      moment (b.L*BinaryBlock.coefficientsPoly v*X^h)=∑ j,v j*m (j.val+h) := by
    simp only [BinaryBlock.coefficientsPoly,Finset.mul_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show b.L*(C (v i)*X^i.val)*X^h=C (v i)*(b.L*X^(i.val+h)) by rw [pow_add];ring,
      ← smul_eq_C_mul,map_smul];rfl
  have qsum := coeffs (fun j => b.q.coeff j.val)
  rw [BinaryBlock.coefficientsPoly_repr _ b.dq,annQ _ hh] at qsum
  have gsum := annG h hh
  rw [monic_split_coefficients b.monic b.dg,mul_add,add_mul,map_add,coeffs, mul_assoc,← pow_add] at gsum
  change (∑ j : Fin (b.n+1), (C (b.q.coeff j)*X-C (b.g.coeff j))*C (m (j.val+h))) =
    C (m ((b.n+1)+h))
  have gs : -(∑ j : Fin (b.n+1), b.g.coeff j*m (j.val+h))=m (b.n+1+h) := by
    change m (b.n+1+h)+_=0 at gsum
    linear_combination -gsum
  simp_rw [sub_mul,mul_right_comm _ (X : K[X]),← map_mul C]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,← map_sum,← qsum,map_zero,zero_mul,zero_sub,← map_neg,gs]

#print axioms constant_pencil_moments
#print axioms stable_apolar_row
end
end WTensor.BinaryCover
