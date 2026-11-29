import BinaryStableMoments
import BinaryRank
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

def unshift (a : K) : K[X] →ₗ[K] K[X] where
  toFun p := p.comp (X-C a)
  map_add' _ _ := add_comp
  map_smul' r p := by simp [smul_eq_C_mul,mul_comp]

/-- All coefficients and both apolar equations for a pencil with numerator
    one, retaining the changes of the original binary coordinates. -/
structure InputPencil (F : BinaryForm K) where
  block : AffineBlock K
  translate : K
  normal : F.Normal
  moment : K[X] →ₗ[K] K
  formula : moment = (F.moment.comp (BinaryBlock.back normal.u F.d)).comp (unshift translate)
  count : block.n+1=F.apolarDegree
  degree : 2*block.n+block.δ=F.d
  one : block.L=1
  annihilate : ∀ P : K[X], P.natDegree+(block.n+1)≤F.d → moment (block.g*P)=0
  dual : ∀ h < block.n, moment (block.q*X^h)=0

/-- A reciprocal Hankel row already yields q of degree at most n. Its
    missing homogeneous degrees may all be placed at infinity, so L=1
    suffices for the apolar input and no numerator-root avoidance is needed. -/
theorem input_pencil [IsAlgClosed K] [CharZero K] (F : BinaryForm K)
    (hd : 0<F.d) (hn : F.entry≠0) : Nonempty (InputPencil F) := by
  obtain ⟨N⟩ := F.exists_normal hd hn
  obtain ⟨q,dq,cop,dual⟩ := N.chart.dual_top
  have qn : q≠0 := by
    intro eq
    have h := dual (X^N.b.n) (by simp)
    simp [eq] at h
  obtain ⟨a,ha⟩ : ∃ a : K, q.eval a≠0 := by
    by_contra! z
    exact qn (Polynomial.funext fun a => by simp [z])
  let h := X+C a
  let back := X-C a
  let b : AffineBlock K := {
    n := N.b.n
    δ := N.b.hinges+N.b.passive
    g := N.chart.g.comp h
    q := q.comp h
    L := 1
    monic := N.chart.monic.comp_X_add_C a
    dg := by simpa [h,natDegree_comp] using N.chart.exactDegree
    dq := by simpa [h,natDegree_comp] using dq
    hq := by simpa [h,coeff_zero_eq_eval_zero,eval_comp] using ha
    dl := by simp
    cop := cop.map (compRingHom h) }
  have cancel (P : K[X]) : (P.comp h).comp back=P := by
    rw [comp_assoc];simp [h,back,add_comp]
  have size : 2*b.n+b.δ=F.d := by
    change 2*N.b.n+(N.b.hinges+N.b.passive)=_
    simpa [BinaryBlock.degree,Nat.add_assoc] using N.degree_eq
  refine ⟨⟨b,a,N,N.b.value.comp (unshift a),by rw [N.moment_eq],N.c_eq,size,rfl,?_,?_⟩⟩
  · intro P dp
    change N.b.value (((N.chart.g.comp h)*P).comp back)=0
    rw [mul_comp,cancel]
    apply N.chart.apolar
    rw [N.degree_eq]
    simpa [b,back,natDegree_comp] using dp
  · intro j hj
    change N.b.value (((q.comp h)*X^j).comp back)=0
    rw [mul_comp,cancel,pow_comp,X_comp]
    have small : (back^j).natDegree<N.b.n := by simpa [back] using hj
    rw [dual (back^j) small.le,coeff_eq_zero_of_natDegree_lt small]

theorem InputPencil.stable {F : BinaryForm K} (b : InputPencil F) :
    let m := fun k => b.moment (X^k)
    ∀ k ≤ 2*b.block.n, pencilObserver b.block.pencil m (AdjoinRoot.root b.block.pencil.equation^k)=C (m k) := by
  have h := stable_apolar_row b.block b.moment (by
    intro j hj
    rw [b.one,one_mul]
    apply b.annihilate
    rw [natDegree_X_pow,← b.degree];omega) (by simpa [b.one] using b.dual)
  simpa [b.one] using h

#print axioms input_pencil
#print axioms InputPencil.stable
/-- Specializing the state at t=0 recovers every original transformed moment
    throughout degree d, including the entries above the constant Hankel range. -/
theorem InputPencil.at_zero {F : BinaryForm K} (b : InputPencil F) :
    let m := fun k => b.moment (X^k)
    ∀ k ≤ F.d, ((pencilObserver b.block.pencil m (AdjoinRoot.root b.block.pencil.equation^k)).eval 0)=m k := by
  classical
  let B := b.block
  let p := B.pencil
  let m := fun k => b.moment (X^k)
  let obs := pencilObserver p m
  dsimp only
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases low : k<p.dim
    · let i : Fin p.dim := ⟨k,low⟩
      change (obs _).eval 0=_
      rw [show AdjoinRoot.root p.equation^k=p.basis i from (p.basis_pow i).symm]
      change ((p.basis.constr K[X] (fun j => C (m j.val))) (p.basis i)).eval 0=_
      rw [Basis.constr_basis,eval_C]
    · let v := k-p.dim
      have kv : k=p.dim+v := by dsimp [v];omega
      have ann := b.annihilate (X^v) (by rw [natDegree_X_pow,add_comm];exact kv ▸ hk)
      have lo : B.g=X^p.dim+BinaryBlock.coefficientsPoly (fun j : Fin p.dim => B.g.coeff j) := by
        exact monic_split_coefficients B.monic B.dg
      change b.moment (B.g*X^v)=0 at ann
      rw [lo,add_mul,map_add,← pow_add] at ann
      simp only [BinaryBlock.coefficientsPoly,Finset.sum_mul,map_sum] at ann
      have eq : ∀ i : Fin p.dim, b.moment (C (B.g.coeff i)*X^i.val*X^v)=B.g.coeff i*m (i.val+v) := by
        intro i
        rw [mul_assoc,← pow_add,← smul_eq_C_mul,map_smul];rfl
      simp_rw [eq] at ann
      change (obs (AdjoinRoot.root p.equation^k)).eval 0=m k
      rw [kv,pow_add,p.root_power,Finset.sum_mul,map_sum,eval_finset_sum]
      have terms (i : Fin p.dim) :
          (obs ((p.a i • p.basis i)*AdjoinRoot.root p.equation^v)).eval 0=
            -(B.g.coeff i*m (i.val+v)) := by
        rw [smul_mul_assoc,map_smul,p.basis_pow,← pow_add,smul_eq_mul,eval_mul]
        have less : i.val+v<k := by rw [kv];exact Nat.add_lt_add_right i.isLt v
        have hh := ih _ less (by omega)
        change (obs _).eval 0=m _ at hh
        rw [hh]
        change (C (B.q.coeff i)*X-C (B.g.coeff i)).eval 0*_=_
        simp
      simp_rw [terms]
      rw [Finset.sum_neg_distrib]
      change m (p.dim+v)+_=0 at ann
      exact (eq_neg_of_add_eq_zero_left ann).symm

#print axioms InputPencil.at_zero
/-- Evaluate an arbitrary original test after both verified coordinate
    changes. At the atom level the inverse transformations act slot by slot. -/
theorem InputPencil.original_test {F : BinaryForm K} (b : InputPencil F) (P : K[X]) :
    b.moment ((BinaryBlock.forward b.normal.u F.d P).comp (X+C b.translate))=F.moment P := by
  rw [b.formula]
  change F.moment (BinaryBlock.back b.normal.u F.d
    (((BinaryBlock.forward b.normal.u F.d P).comp (X+C b.translate)).comp (X-C b.translate)))=_
  rw [comp_assoc]
  simp [add_comp,BinaryBlock.back_forward]

/-- Input pencils have L=1. For any list of them the central numerator
    never vanishes, even at a point at which several local maps ramify. -/
theorem numerator_one_cut [IsAlgClosed K] [CharZero K] (bs : List (AffineBlock K))
    (one : ∀ b ∈ bs,b.L=1) :
    ∃ bad : Finset K, ∀ e ∉ bad, Nonempty (CutAlgebra bs e ≃ₐ[K] (Fin (cutSize bs) → K)) := by
  apply normalized_cut_points
  have mem (i : Slots bs) : slotBlock bs i ∈ bs := by
    clear one
    induction bs with
    | nil => exact i.elim
    | cons b bs ih =>
      cases i with
      | none => exact List.mem_cons_self
      | some i => exact List.mem_cons_of_mem _ (ih i)
  intro t z _ _
  simp [fun i => one _ (mem i)]

#print axioms InputPencil.original_test
#print axioms numerator_one_cut
end
end WTensor.BinaryCover
