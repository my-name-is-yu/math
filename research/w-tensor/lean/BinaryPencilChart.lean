import BinaryChart
import BinaryFiberAlgebra

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K]

/-- For g(z)-t q(z) with g monic and deg q < deg g, store its coefficients
    in the exact form used by the companion and coordinate ring. -/
def pencilOf (n δ : ℕ) (g q L : K[X]) (hq : q.coeff 0 ≠ 0) : Pencil K where
  n := n
  excess := δ
  a := fun j => C (q.coeff j) * X - C (g.coeff j)
  affine := fun j => (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  varying := by
    have hn := natDegree_C_mul (p := (X : K[X])) hq
    rw [natDegree_X] at hn
    change (C (q.coeff 0)*X-C (g.coeff 0)).natDegree=1
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hn];simp),hn]
  L := fun j => L.coeff j

theorem pencilOf_equation (n δ : ℕ) (g q L : K[X]) (gm : g.Monic)
    (dg : g.natDegree=n+1) (dq : q.natDegree ≤ n) (hq : q.coeff 0 ≠ 0) :
    (pencilOf n δ g q L hq).equation = g.map C - C X * q.map C := by
  classical
  let p := pencilOf n δ g q L hq
  have localCoeff (k : ℕ) : p.terms.coeff k =
      if k < n+1 then C (q.coeff k) * X - C (g.coeff k) else 0 := by
    simp only [Pencil.terms,finset_sum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial]
    by_cases h : k < n+1
    · rw [if_pos h]
      change (∑ x : Fin (n+1), if x.val=k then C (q.coeff x) * X - C (g.coeff x) else 0) = _
      rw [Finset.sum_eq_single (⟨k,h⟩ : Fin (n+1))]
      · simp [p,pencilOf]
      · intro j _ hj; exact if_neg (by intro eq;exact hj (Fin.ext eq))
      · simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; dsimp [p,pencilOf] at this;omega)
  apply Polynomial.ext
  intro k
  change (X^(n+1)-p.terms).coeff k = _
  rw [coeff_sub,localCoeff,coeff_X_pow,coeff_sub,coeff_map,coeff_C_mul,coeff_map]
  rcases lt_trichotomy k (n+1) with lt|eq|gt
  · simp [lt,lt.ne,lt.ne']
  · subst k
    have z := coeff_eq_zero_of_natDegree_lt (show q.natDegree<n+1 by omega)
    have g1 : g.coeff (n+1)=1 := dg ▸ gm.coeff_natDegree
    simp [g1,z]
  · have v := coeff_eq_zero_of_natDegree_lt (show g.natDegree<k by omega)
    have w := coeff_eq_zero_of_natDegree_lt (show q.natDegree<k by omega)
    simp [gt.not_lt,gt.ne,gt.ne',v,w]

/-- First choose infinity at a zero of q (possibly the original infinity).
    Then choose the zero of the pole factor outside all forbidden base fibers. -/
def pointChange (η : Option K) (u : K) (c : ℕ) (p : K[X]) : K[X] :=
  (η.elim p (fun x => BinaryBlock.forward x c p)).comp (X+C u)

theorem point_chart [IsAlgClosed K] [Infinite K] {n : ℕ} (g q : K[X])
    (dg : g.natDegree=n+1) (dq : q.natDegree ≤ n+1) (qn : q ≠ 0) (cop : IsCoprime g q)
    (avoid : Finset K) : ∃ (η : Option K) (u a : K), a ≠ 0 ∧
      let G := C a * pointChange η u (n+1) g
      let Q := C a * pointChange η u (n+1) q
      G.Monic ∧ G.natDegree=n+1 ∧ Q.natDegree ≤ n ∧ Q.coeff 0 ≠ 0 ∧
        G.coeff 0 / Q.coeff 0 ∉ avoid := by
  classical
  have chart : ∃ η : Option K,
      let tr := fun p => η.elim p (fun x => BinaryBlock.forward x (n+1) p)
      (tr g).natDegree=n+1 ∧ (tr q).natDegree ≤ n ∧ tr q ≠ 0 := by
    by_cases small : q.natDegree ≤ n
    · exact ⟨none,dg,small,qn⟩
    have eq : q.natDegree=n+1 := by omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree qn];exact_mod_cast (show q.natDegree ≠ 0 by omega))
    have nz : g.eval x ≠ 0 := by
      have h := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp cop x
      simpa [show q.eval x = 0 from hx] using h
    have top := BinaryBlock.forward_top x (n+1) g
    have deg := BinaryBlock.forward_bound (u := x) (le_of_eq dg)
    have qdeg := BinaryBlock.forward_bound (u := x) dq
    have qne : BinaryBlock.forward x (n+1) q ≠ 0 := by
      intro h
      have e := BinaryBlock.back_forward x (n+1) q
      rw [h,map_zero] at e
      exact qn e.symm
    refine ⟨some x,le_antisymm deg (le_natDegree_of_ne_zero (top ▸ nz)),?_,qne⟩
    have qt : (BinaryBlock.forward x (n+1) q).coeff (n+1)=0 :=
      (BinaryBlock.forward_top x (n+1) q).trans hx
    change (BinaryBlock.forward x (n+1) q).natDegree ≤ n
    apply Nat.le_of_not_gt
    intro bad
    have e : (BinaryBlock.forward x (n+1) q).natDegree=n+1 := by omega
    exact leadingCoeff_ne_zero.mpr qne (by rw [leadingCoeff,e];exact qt)
  obtain ⟨η,hd,hq,hn⟩ := chart
  let tr := fun p : K[X] => η.elim p (fun x => BinaryBlock.forward x (n+1) p)
  let G := tr g
  let Q := tr q
  change G.natDegree=n+1 at hd
  change Q.natDegree ≤ n at hq
  change Q ≠ 0 at hn
  have diff (t : K) : G-C t*Q ≠ 0 := by
    intro z
    have e := congrArg natDegree (sub_eq_zero.mp z)
    have le := natDegree_C_mul_le t Q
    omega
  let guard := Q * ∏ t ∈ avoid, (G-C t*Q)
  have guard_ne : guard ≠ 0 := mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr fun t _ => diff t)
  obtain ⟨u,hu⟩ : ∃ u : K, guard.eval u ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    apply guard_ne
    exact Polynomial.funext fun v => by rw [h v,eval_zero]
  change (Q * ∏ t ∈ avoid, (G-C t*Q)).eval u ≠ 0 at hu
  rw [eval_mul,eval_prod] at hu
  have zq := (mul_ne_zero_iff.mp hu).1
  have keep : G.eval u / Q.eval u ∉ avoid := by
    intro mem
    have val := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2) _ mem
    simp [zq] at val
  let V := G.comp (X+C u)
  have vd : V.natDegree=n+1 := by simpa [V,natDegree_comp] using hd
  have vn : V ≠ 0 := by intro hz;simp [hz] at vd
  let a := V.leadingCoeff⁻¹
  have an : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr vn)
  refine ⟨η,u,a,an,monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr vn)),?_,?_,?_,?_⟩
  · change (C a*V).natDegree=n+1
    rwa [natDegree_C_mul an]
  · change (C a * Q.comp (X+C u)).natDegree ≤ n
    simpa [natDegree_C_mul an,natDegree_comp] using hq
  · change (C a * Q.comp (X+C u)).coeff 0 ≠ 0
    simpa [coeff_zero_eq_eval_zero,eval_comp,an] using zq
  · change (C a * G.comp (X+C u)).coeff 0 / (C a * Q.comp (X+C u)).coeff 0 ∉ avoid
    simpa [coeff_zero_eq_eval_zero,eval_comp,mul_div_mul_left _ _ an] using keep

#print axioms pencilOf_equation
#print axioms point_chart

end
end WTensor.BinaryCover
