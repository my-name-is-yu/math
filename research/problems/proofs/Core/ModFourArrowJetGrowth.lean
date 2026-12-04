import Core.ModFourArrowGrowth
import Core.ModFourHessianGrowth

namespace ModFourGrowth
open Matrix Finset
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def halfBorder (w : ι → R) (T : Matrix ι ι R) : R :=
  ((diagonal w * T.map (fun x => x^2))*T.adjugate).trace-(∑ i,w i)*T.det

private theorem hp [CharP R 2] (A : Matrix ι ι R) : A.permanent=A.det := by
  have hz : (2:R)=0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R 2
  rw [permanent_det_odd,hz,zero_mul,add_zero]

theorem halfBorder_minors {n : ℕ} [CharP R 2] (w : Fin (n+1) → R)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    halfBorder w T =
      (∑ i,∑ j,w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent)
        -(∑ i,w i)*T.permanent := by
  simp only [halfBorder,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,diagonal_apply,
    Matrix.map_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    adjugate_fin_succ_eq_det_submatrix,CharTwo.neg_eq,one_pow,one_mul,hp]

/-- The surviving quadratic form in the dependent-border slice. -/
def arrowQuadratic (w : ι → R) (Y : Matrix ι ι R) : R :=
  (diagonal w * Y^2).trace

set_option maxHeartbeats 700000 in
theorem halfBorder_jet [CharP R 2] (w : ι → R) (Y : Matrix ι ι R) (diag0 : ∀ i,Y i i=0)
    (e : R) (nil : e^3=0) :
    halfBorder w (1+e • Y) = e^2*arrowQuadratic w Y := by
  let T := 1+e • Y
  let W := diagonal w
  let E := W*(Y.map fun x => x^2)
  let K := 1-e • Y+e^2 • Y^2
  have powers : T.map (fun x => x^2)=1+e^2 • Y.map (fun x => x^2) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [T,diag0]
    · simp [T,h,mul_pow]
  have inv : T*K=1 := by
    change (1+e • Y)*(1-e • Y+e^2 • Y^2)=1
    rw [←smul_pow]
    have c : (e • Y)^3=0 := by simp [smul_pow,nil]
    have alg (J : Matrix ι ι R) : (1+J)*(1-J+J^2)=1+J^3 := by noncomm_ring
    calc _=1+(e • Y)^3 := alg _
         _=1 := by rw [c]; simp
  have aj : T.adjugate=T.det • K := by
    calc T.adjugate=T.adjugate*(T*K) := by rw [inv,mul_one]
         _=T.det • K := by rw [← Matrix.mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]
  have e4 : e^2*e^2=0 := by linear_combination e*nil
  have trY : Y.trace=0 := by simp [Matrix.trace,Matrix.diag_apply,diag0]
  have trWY : (W*Y).trace=0 := by simp [W,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,diag0]
  have trE : E.trace=0 := by simp [E,W,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,diag0]
  have trW : W.trace=∑ i,w i := trace_diagonal _
  obtain ⟨z,h⟩ := det_linear_remainder (1 : Matrix ι ι R) Y e
  simp only [det_one,adjugate_one,one_mul,trY,mul_zero,add_zero] at h
  have de : T.det=1+e^2*z := h
  have quad : ((W+e^2 • E)*K).trace=(∑ i,w i)+e^2*arrowQuadratic w Y := by
    simp [K,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,smul_smul,trace_add,trace_sub,
      trace_smul,e4,trWY,trE,trW,arrowQuadratic,W]
    ring_nf
    simp [nil]
  change ((W*T.map _)*T.adjugate).trace-_=_
  rw [aj,powers,Matrix.mul_add,mul_one,Matrix.mul_smul]
  rw [Matrix.mul_smul]
  change (T.det • ((W+e^2 • E)*K)).trace-(∑ i,w i)*T.det=_
  rw [trace_smul,smul_eq_mul,quad,de]
  linear_combination (z*arrowQuadratic w Y)*e4

theorem arrow_polar (w : ι → R) (U V : Matrix ι ι R) :
    arrowQuadratic w (U+V)-arrowQuadratic w U-arrowQuadratic w V =
      (diagonal w*(U*V+V*U)).trace := by
  simp [arrowQuadratic,pow_two,Matrix.add_mul,Matrix.mul_add,trace_add]
  ring

/-- Matrix unit Eij pairs only with Eji on the off-diagonal subspace. -/
theorem arrow_pair (w : ι → R) (i j k l : ι) :
    (diagonal w*((single i j (1:R))*(single k l 1)+(single k l 1)*(single i j 1))).trace =
      if j=k ∧ l=i then w i+w j else 0 := by
  by_cases hj : j=k <;> by_cases hi : l=i <;>
    simp_all [Matrix.mul_add,trace_add,trace_mul_single,ne_comm]

#print axioms halfBorder_minors
#print axioms halfBorder_jet
#print axioms arrow_polar
#print axioms arrow_pair
end
end ModFourGrowth

namespace ModFourGrowth
open Matrix Finset
variable {R S : Type*} [CommRing R] [CommRing S] [CharP S 2]

/-- The exact integral half in the border formula reduces to the adjugate
expression whose mixed coefficients are given by halfBorder_jet and arrow_pair. -/
theorem reduce_halfMinors {n : ℕ} (red : R →+* S) (w : Fin (n+1) → R)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    red (halfMinors w T)=halfBorder (red ∘ w) (T.map red) := by
  rw [halfBorder_minors]
  simp [halfMinors,Matrix.permanent]

#print axioms reduce_halfMinors
end ModFourGrowth

namespace ModFourGrowth
open Matrix Finset
noncomputable section
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharP F 2]

abbrev Off (ι : Type*) [Fintype ι] [DecidableEq ι] := ↥((univ : Finset ι).offDiag)

private def rev : Equiv.Perm (Off ι) where
  toFun p := ⟨p.val.swap,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp p.property).2.2.symm⟩⟩
  invFun p := ⟨p.val.swap,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp p.property).2.2.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def unitDir (p : Off ι) : Matrix ι ι F := single p.val.1 p.val.2 1

/-- Full rank of the actual polarization of the arrow quadratic on all ordered
off-diagonal matrix units, for any number of distinct residue-field weights. -/
theorem arrow_offdiag_rank (w : ι → F) (distinct : Function.Injective w) :
    (Matrix.of (fun p q : Off ι => arrowQuadratic w (unitDir p+unitDir q)
      -arrowQuadratic w (unitDir p)-arrowQuadratic w (unitDir q))).rank =
      Fintype.card ι * Fintype.card ι - Fintype.card ι := by
  let d (p : Off ι) := w p.val.1+w p.val.2
  have dn (p : Off ι) : d p≠0 := by
    have ne : p.val.1 ≠ p.val.2 := (mem_offDiag.mp p.property).2.2
    simpa [d,←CharTwo.sub_eq_add] using sub_ne_zero.mpr (distinct.ne ne)
  have eqn : (Matrix.of (fun p q : Off ι => arrowQuadratic w (unitDir p+unitDir q)
        -arrowQuadratic w (unitDir p)-arrowQuadratic w (unitDir q))) =
        (diagonal d).submatrix id rev := by
    ext p q
    change arrowQuadratic w (unitDir p+unitDir q)-_-_=_
    rw [arrow_polar]
    simp only [unitDir,arrow_pair,submatrix_apply,id_eq,diagonal_apply]
    have iff : p.val.2=q.val.1 ∧ q.val.2=p.val.1 ↔ p=rev q := by
      change _ ↔ p=⟨q.val.swap,_⟩
      rw [Subtype.ext_iff, Prod.ext_iff]; simp [eq_comm, and_comm]
    simp only [iff,d]
  rw [eqn]
  have di : (diagonal d).det≠0 := by rw [det_diagonal]; exact prod_ne_zero_iff.mpr (fun i _ => dn i)
  rw [show ((diagonal d).submatrix id rev).rank=(diagonal d).rank from
    Matrix.rank_submatrix _ (Equiv.refl _) rev,
    rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero di)]
  exact (Fintype.card_coe _).trans (by rw [offDiag_card,card_univ])

#print axioms arrow_offdiag_rank
end
end ModFourGrowth
