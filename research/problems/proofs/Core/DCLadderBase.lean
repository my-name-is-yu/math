import Core.DCAuditThree
namespace DCLadder
noncomputable section
open Matrix Polynomial Module Finset DCAudit
variable {k : Type*} [Field k] [Infinite k] {n m r : ℕ}

/-- Rank bounds on an affine line also bound its direction. Extract the
pivot minor of the direction and use infinitude of the field. -/
theorem direction_rank (a h : Sq n k) (s : ℕ) (bound : ∀ t : k,(a+t • h).rank ≤ s) :
    h.rank ≤ s := by
  classical
  obtain ⟨P,Q,e,hP,hQ,he⟩ := h.exists_rank_normal_form
  let f (x : Sq n k) := ((P*x*Q).submatrix e.symm e.symm).submatrix Sum.inl Sum.inl
  have fh : f h=1 := by dsimp only [f]; rw [he]; ext; simp
  have lin (t : k) : f (a+t • h)=f a+t • (1:Sq h.rank k) := by
    rw [←fh]; simp [f,Matrix.mul_add,Matrix.add_mul]; rfl
  let p := (line (1 : Sq h.rank k) (f a)).det
  have ev (t : k) : p.eval t=(1+t • f a).det := by
    change (evalRingHom t) _=_
    rw [(evalRingHom t).map_det]; exact congrArg Matrix.det (eval_line _ _ _)
  obtain ⟨t,ht,hn⟩ : ∃ t : k,t≠0 ∧ p.eval t≠0 := by
    by_contra! bad
    have zero : p=0 := p.eq_of_infinite_eval_eq 0
      (((Set.finite_singleton (0:k)).infinite_compl).mono (fun x hx => by simpa using bad x hx))
    have := ev 0; simp [zero] at this
  have prod : t • f (a+t⁻¹ • h)=1+t • f a := by rw [lin,smul_add,smul_smul,mul_inv_cancel₀ ht,one_smul,add_comm]
  have nz : (f (a+t⁻¹ • h)).det≠0 := by
    rw [ev,←prod,det_smul] at hn; exact right_ne_zero_of_mul hn
  have high := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  let x := a+t⁻¹ • h
  have sub := rank_submatrix_le ((P*x*Q).submatrix e.symm e.symm) Sum.inl Sum.inl
  rw [rank_submatrix] at sub
  change (f x).rank≤(P*x*Q).rank at sub
  have comp := (rank_mul_le_left (P*x) Q).trans (rank_mul_le_right P x)
  change (f x).rank=Fintype.card (Fin h.rank) at high
  simp only [Fintype.card_fin] at high
  exact high ▸ (sub.trans (comp.trans (bound _)))

/-- The boundary data available at any regular output above an input of
corank at least three. The kernel is an affine space of singular points. -/
theorem translated_data (a : Sq n k) (ha : 3 ≤ n-a.rank) (A : Sq m k)
    (F : Sq n k →ₗ[k] Sq m k) (rep : ∀ x,(A+F x).det=x.det)
    (reg : m-(A+F a).rank≤1) :
    ∃ (r : ℕ) (G : Sq n k →ₗ[k] Mat (Border r) k) (c : k),
      m=r+1 ∧ c≠0 ∧ (∀ x,(normal+G x).det=c*(a+x).det) := by
  let B := A+F a
  have hd : a.det=0 := by
    by_contra ne
    have big := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))
    simp only [Fintype.card_fin] at big; omega
  have cor : Fintype.card (Fin m)-B.rank=1 := by
    have hdB : B.det=0 := (rep a).trans hd
    have less := det_rank_drop B hdB
    simp only [Fintype.card_fin]; change m-B.rank≤1 at reg; omega
  obtain ⟨P,Q,e,hP,hQ,he⟩ := B.exists_rank_normal_form
  generalize hg : Fintype.card (Fin m)-B.rank=d at e he
  have : d=1 := hg.symm.trans cor
  clear hg
  subst d
  let G : Sq n k →ₗ[k] Mat (Border B.rank) k := {
    toFun x := (P*F x*Q).submatrix e.symm e.symm
    map_add' x y := by simp [Matrix.mul_add,Matrix.add_mul]; rfl
    map_smul' t x := by simp; rfl }
  have base : (P*B*Q).submatrix e.symm e.symm=normal := by rw [he]; ext; simp [normal]
  have nz := mul_ne_zero ((isUnit_iff_isUnit_det _).mp hP).ne_zero ((isUnit_iff_isUnit_det _).mp hQ).ne_zero
  refine ⟨B.rank,G,P.det*Q.det,?_,nz,?_⟩
  · simp only [Fintype.card_fin] at cor; omega
  · intro x
    have eqn : normal+G x=(P*(B+F x)*Q).submatrix e.symm e.symm := by
      rw [←base]; simp [G,Matrix.mul_add,Matrix.add_mul]; rfl
    rw [eqn,det_submatrix_equiv_self,det_mul,det_mul]
    have hb : B+F x=A+F (a+x) := by simp [B,add_assoc]
    rw [hb,rep]; ring

def row (G : Sq n k →ₗ[k] Mat (Border r) k) : Sq n k →ₗ[k] (Fin r → k) where
  toFun x i := G x edge (.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def col (G : Sq n k →ₗ[k] Mat (Border r) k) : Sq n k →ₗ[k] (Fin r → k) where
  toFun x i := G x (.inl i) edge
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def boundary (G : Sq n k →ₗ[k] Mat (Border r) k) :=
  (((dotProductEquiv k (Fin r)).toLinearMap).comp (row G)).prod (col G)

theorem line_value {ι : Type*} [Fintype ι] [DecidableEq ι] (A H : Mat ι k) (t : k) :
    (line A H).det.eval t=(A+t • H).det := by
  change (evalRingHom t) _=_
  rw [(evalRingHom t).map_det]; exact congrArg Matrix.det (eval_line _ _ _)

theorem at_lines (a : Sq n k) (G : Sq n k →ₗ[k] Mat (Border r) k) (c : k)
    (rep : ∀ x,(normal+G x).det=c*(a+x).det) (x y : Sq n k) :
    (line (normal+G x) (G y)).det=C c*(line (a+x) y).det := by
  apply Polynomial.funext; intro t
  rw [eval_mul,eval_C,line_value,line_value]
  simpa [add_assoc] using rep (x+t • y)

theorem boundary_tests (a : Sq n k) (ha : 3 ≤ n-a.rank)
    (G : Sq n k →ₗ[k] Mat (Border r) k) (c : k) (hc : c≠0)
    (rep : ∀ x,(normal+G x).det=c*(a+x).det) :
    (∀ y,G y edge edge=0) ∧ (∀ y,((boundary G) y).1 ((boundary G y).2)=0) ∧
    (∀ h ∈ LinearMap.ker (boundary G),2 ≤ n-(a+h).rank) := by
  have lin := at_lines a G c rep
  have high (y : Sq n k) : (X:k[X])^3 ∣ (line normal (G y)).det := by
    have eqn := lin 0 y
    simp only [map_zero,zero_add,add_zero] at eqn
    rw [eqn]; exact dvd_mul_of_dvd_right ((rank_order a 3).mpr (by simpa using ha) y) _
  have corner (y : Sq n k) := corner_zero (G y) ((pow_dvd_pow X (by decide : 2≤3)).trans (high y))
  refine ⟨corner,fun y => quadratic_null (G y) (high y),?_⟩
  intro h hh
  change boundary G h=0 at hh
  have hr : row G h=0 := (dotProductEquiv k _).injective (by rw [map_zero]; exact congrArg Prod.fst hh)
  have hv : col G h=0 := congrArg Prod.snd hh
  have zr (j : Border r) : ((normal+G h) : Mat (Border r) k) edge j=0 := by
    rcases j with j|j
    · simpa [normal,edge,row] using congrFun hr j
    · fin_cases j; simpa [normal,edge] using corner h
  have zc (i : Border r) : ((normal+G h) : Mat (Border r) k) i edge=0 := by
    rcases i with i|i
    · simpa [normal,edge,col] using congrFun hv i
    · fin_cases i; simpa [normal,edge] using corner h
  suffices z : ∀ y, (X:k[X])^2 ∣ (line (a+h) y).det by
    simpa using (rank_order (a+h) 2).mp z
  intro y
  have z := double_factor (normal+G h) (G y) zr zc (corner y)
  have dv : (X:k[X])^2 ∣ (line (normal+G h) (G y)).det := ⟨_,z⟩
  rw [lin,(isUnit_iff_ne_zero.mpr hc |>.map (C : k →+* k[X])).dvd_mul_left] at dv
  exact dv

theorem translated_size (a : Sq n k) (ha : 3 ≤ n-a.rank) (A : Sq m k)
    (F : Sq n k →ₗ[k] Sq m k) (rep : ∀ x,(A+F x).det=x.det)
    (reg : m-(A+F a).rank≤1) : 2*n+1 ≤ m := by
  obtain ⟨s,G,c,rfl,nz,hg⟩ := translated_data a ha A F rep reg
  obtain ⟨_,null,low⟩ := boundary_tests a ha G c nz hg
  suffices bd : finrank k (LinearMap.ker (boundary G)) ≤ n*(n-2) by
    simpa using ModFourDC.regular_size (by omega : 2≤n) (boundary G) null bd
  apply flanders
  intro h hh
  have le := direction_rank a h (n-2) (fun t => by
    have bound := low (t • h) ((LinearMap.ker _).smul_mem t hh); omega)
  omega

end
end DCLadder
