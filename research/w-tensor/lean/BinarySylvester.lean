import BinaryApolarity

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryBlock

noncomputable section
variable {K : Type*} [Field K]

/-- Lagrange interpolation of the remainder gives symmetric powers at the
    distinct roots. Only the homogeneous degree-k annihilation is used. -/
theorem nodes_of_separable_apolar [IsAlgClosed K] (b : BinaryBlock K) (g : K[X])
    (mon : g.Monic) (sep : g.Separable) (ann : b.Apolar g.natDegree g) :
    ∃ z w : Fin g.natDegree → K, ∀ Q : K[X], Q.natDegree ≤ b.degree →
      b.value Q = ∑ i, w i * Q.eval (z i) := by
  classical
  have card := card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain (K := K) g)
  let e := (Fintype.equivFinOfCardEq card).symm
  let z := fun i : Fin g.natDegree => (e i).val
  have inj : Set.InjOn z (↑(Finset.univ : Finset (Fin g.natDegree))) :=
    (Subtype.val_injective.comp e.injective).injOn
  refine ⟨z, fun i => b.value (Lagrange.basis Finset.univ z i), fun Q hQ => ?_⟩
  have root (i : Fin g.natDegree) : g.eval (z i) = 0 := by
    have hr := (e i).property
    simpa [z] using (mem_rootSet_of_ne mon.ne_zero).mp hr
  have rem : b.value Q = b.value (Q %ₘ g) := by
    by_cases h : Q.natDegree < g.natDegree
    · rw [(modByMonic_eq_self_iff mon).mpr ((degree_le_natDegree).trans_lt (by
        rw [degree_eq_natDegree mon.ne_zero]; exact_mod_cast h))]
    · have hz := ann (Q /ₘ g) (by rw [natDegree_divByMonic Q mon]; omega)
      have he := congrArg b.value (modByMonic_add_div Q mon)
      simpa [map_add,hz] using he.symm
  have hd : (Q %ₘ g).degree < (Finset.univ : Finset (Fin g.natDegree)).card := by
    simpa [degree_eq_natDegree mon.ne_zero] using degree_modByMonic_lt Q mon
  have inter := Lagrange.eq_interpolate (f := Q %ₘ g) inj hd
  rw [rem, inter, Lagrange.interpolate_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul,map_smul]
  have ev : (Q %ₘ g).eval (z i) = Q.eval (z i) := by
    simpa using (eval₂_modByMonic_eq_self_of_root (f := RingHom.id K) (p := Q)
      (by exact mon) (by simpa using root i))
  simp [ev,mul_comm]

/-- A nonsquarefree apolar equation supplies a double finite root in a monic chart. -/
theorem double_dvd_of_not_separable [IsAlgClosed K] {g : K[X]} (h : ¬g.Separable) :
    ∃ a : K, (X-C a)^2 ∣ g := by
  classical
  change ¬IsCoprime g g.derivative at h
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K] at h
  push_neg at h
  obtain ⟨a,ha,hd⟩ := h
  have hr : g.eval a = 0 := by simpa using ha
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot).mpr hr
  have hz : Q.eval a = 0 := by simpa [hQ,derivative_mul] using hd
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot).mpr hz
  exact ⟨a,q,by rw [hQ,hq,pow_two,mul_assoc]⟩

/-- The exceptional parameters of a coprime pencil lie among the images
    of the roots of its nonzero Wronskian. -/
theorem cofinite_separable_pencil [IsAlgClosed K] [CharZero K] {B P : K[X]}
    (cop : IsCoprime B P) (hd : 0 < B.natDegree) :
    ∃ bad : Finset K, ∀ t ∉ bad, (B+C t*P).Separable := by
  classical
  let W := B.derivative*P - B*P.derivative
  have hw : W ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    have dvd : B ∣ B.derivative := cop.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
    have der : B.derivative ≠ 0 := fun x =>
      hd.ne' (natDegree_eq_zero_of_derivative_eq_zero x)
    exact (not_le_of_gt (natDegree_derivative_lt hd.ne')) (natDegree_le_of_dvd dvd der)
  refine ⟨W.roots.toFinset.image (fun a => -B.eval a / P.eval a), fun t ht => ?_⟩
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro a
  by_contra! hh
  obtain ⟨z,z'⟩ := hh
  have h0 : B.eval a + t * P.eval a = 0 := by simpa using z
  have h1 : B.derivative.eval a + t * P.derivative.eval a = 0 := by
    simpa [derivative_mul] using z'
  have hp : P.eval a ≠ 0 := by
    intro h
    have hb : B.eval a = 0 := by simpa [h] using h0
    have ha := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp cop a
    simp [hb,h] at ha
  have wa : W.eval a = 0 := by
    simp only [W,eval_sub,eval_mul]
    linear_combination P.eval a * h1 - P.derivative.eval a * h0
  apply ht
  apply Finset.mem_image.mpr
  refine ⟨a, Multiset.mem_toFinset.mpr ((mem_roots hw).mpr wa), ?_⟩
  apply (div_eq_iff hp).mpr
  linear_combination -h0

theorem exists_separable_pencil [IsAlgClosed K] [CharZero K] {B P : K[X]}
    (cop : IsCoprime B P) (hd : 0 < B.natDegree) :
    ∃ t : K, (B+C t*P).Separable := by
  obtain ⟨bad,h⟩ := cofinite_separable_pencil cop hd
  obtain ⟨t,ht⟩ := Infinite.exists_not_mem_finset bad
  exact ⟨t,h t ht⟩

#print axioms cofinite_separable_pencil

/-- The inverse Hankel matrix gives a polynomial dual to the highest
    coefficient. Its coprimality with the minimal relation is proved at every root. -/
theorem ApolarChart.dual_top [IsAlgClosed K] {b : BinaryBlock K} (A : b.ApolarChart) :
    ∃ P : K[X], P.natDegree ≤ b.n ∧ IsCoprime A.g P ∧
      ∀ Q : K[X], Q.natDegree ≤ b.n → b.value (P*Q) = Q.coeff b.n := by
  classical
  let top : b.Side → K := fun j => if j.val = b.n then 1 else 0
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.hankel_det)) top
  let P := coefficientsPoly v
  have coord (i : b.Side) : b.value (P*X^i.val) = top i := by
    rw [show P = coefficientsPoly v from rfl,moment_sum]
    simpa [Matrix.mulVec,dotProduct,hankel,mul_comm] using congrFun hv i
  have eval_top (Q : K[X]) (hd : Q.natDegree ≤ b.n) : b.value (P*Q) = Q.coeff b.n := by
    conv_lhs => rw [mul_comm,← coefficientsPoly_repr Q hd,moment_sum]
    simp_rw [mul_comm (X^_),coord]
    have eqn (i : b.Side) : (i.val = b.n) ↔ i = Fin.last b.n := @Fin.val_inj (b.n+1) i (Fin.last b.n)
    simp [top,eqn]
  refine ⟨P,coefficientsPoly_degree _,?_,eval_top⟩
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro a
  apply Classical.or_iff_not_imp_left.mpr
  intro notg
  have h0 := not_ne_iff.mp notg
  intro hP
  obtain ⟨G,hg⟩ := dvd_iff_isRoot.mpr (show A.g.eval a = 0 by simpa using h0)
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show P.eval a = 0 by simpa using hP)
  have mG := (monic_X_sub_C a).of_mul_monic_left (hg ▸ A.monic)
  have dg : G.natDegree = b.n := by
    have z := A.exactDegree
    rw [hg,natDegree_mul (X_sub_C_ne_zero _) mG.ne_zero,natDegree_X_sub_C] at z
    omega
  have nz : P ≠ 0 := by
    intro h0
    have e := eval_top (X^b.n) (by simp)
    simp [h0] at e
  have pn : p ≠ 0 := by rintro rfl; simp [hp] at nz
  have dp := coefficientsPoly_degree v
  change P.natDegree ≤ b.n at dp
  rw [hp,natDegree_mul (X_sub_C_ne_zero _) pn,natDegree_X_sub_C] at dp
  have e := A.apolar p (by unfold degree; omega)
  have he : P * G = A.g * p := by rw [hp,hg]; ring
  rw [← he,eval_top G (le_of_eq dg),← dg,mG.coeff_natDegree] at e
  exact one_ne_zero e

/-- A second apolar equation of the complementary homogeneous degree can be
    chosen separable, without postulating Sylvester's binary rank theorem. -/
theorem ApolarChart.complementary_nodes [IsAlgClosed K] [CharZero K] {b : BinaryBlock K}
    (A : b.ApolarChart) :
    ∃ z w : Fin (b.n+1+b.hinges+b.passive) → K, ∀ Q : K[X], Q.natDegree ≤ b.degree →
      b.value Q = ∑ i, w i * Q.eval (z i) := by
  classical
  obtain ⟨P,dp,cop,top⟩ := A.dual_top
  have pn : P ≠ 0 := by
    intro he
    have h := top (X^b.n) (by simp)
    simp [he] at h
  obtain ⟨a,ha⟩ : ∃ a : K, P.eval a ≠ 0 := by
    by_contra! bad
    exact pn (Polynomial.funext (by simpa using bad))
  let n := b.hinges+b.passive
  let R := b.n+1+n
  let V : K[X] := (X-C a)^n
  let B := A.g*V
  have vm : V.Monic := (monic_X_sub_C _).pow _
  have dv : V.natDegree = n := by simp [V]
  have bm : B.Monic := A.monic.mul vm
  have db : B.natDegree = R := by
    rw [show B=A.g*V from rfl,natDegree_mul A.monic.ne_zero vm.ne_zero,A.exactDegree,dv]
  have co : IsCoprime B P := by
    apply IsCoprime.mul_left cop
    apply IsCoprime.pow_left
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro x
    by_cases h : x=a
    · subst x; right; simpa using ha
    · left; simpa [sub_ne_zero] using h
  obtain ⟨t,st⟩ := exists_separable_pencil co (by rw [db];dsimp [R];omega)
  have ds : (C t * P).natDegree < B.natDegree := by
    rw [db]
    have := natDegree_C_mul_le t P
    dsimp [R];omega
  have dm : (B+C t*P).natDegree = R := (natDegree_add_eq_left_of_natDegree_lt ds).trans db
  have sm : (B+C t*P).Monic := bm.add_of_left <| degree_le_natDegree.trans_lt <|
    by rw [degree_eq_natDegree bm.ne_zero]; exact_mod_cast ds
  have ann : b.Apolar (B+C t*P).natDegree (B+C t*P) := by
    rw [dm]
    intro Q hQ
    have bound := natDegree_mul_le (p := V) (q := Q)
    have defd : b.degree = 2*b.n+b.hinges+b.passive := rfl
    have annB := A.apolar (V*Q) (by dsimp [R,n] at hQ; unfold n at dv; omega)
    have qsmall : Q.natDegree < b.n := by dsimp [R,n] at hQ; omega
    rw [add_mul,show B=A.g*V from rfl,mul_assoc,mul_assoc,map_add,annB,zero_add,
      ← smul_eq_C_mul,map_smul,top Q qsmall.le,coeff_eq_zero_of_natDegree_lt qsmall,smul_zero]
  have h := nodes_of_separable_apolar b _ sm st ann
  rwa [dm,show R=b.n+1+b.hinges+b.passive by dsimp [R,n];omega] at h

#print axioms ApolarChart.complementary_nodes
#print axioms nodes_of_separable_apolar

end
end WTensor.BinaryBlock
