import Core.DCAuditCurve
namespace DCAudit
noncomputable section
open Polynomial Matrix Finset Module

theorem atZero_eq : atZero=ModFourDC.reduce4.comp MvPolynomial.constantCoeff := by
  ext <;> simp [atZero]
theorem zv {k : Type*} [CommRing k] (g : Two →+* k) (p : Poly4) :
    zval (g.comp ModFourDC.reduce4) p=g (atZero p) := by rw [atZero_eq]; rfl

theorem factorX {R : Type*} [CommRing R] {d : ℕ} (M : Sq d R[X])
    (h : ∀ i j, (M i j).coeff 0=0) :
    M.det=X^d*(M.map Polynomial.divX).det := by
  have eqn : M=(X:R[X]) • M.map Polynomial.divX := by
    funext i j
    exact (by simpa [h] using (X_mul_divX_add (M i j)).symm : M i j=X*(M i j).divX)
  calc M.det=((X:R[X]) • M.map Polynomial.divX).det := congrArg Matrix.det eqn
       _=_ := by rw [det_smul,Fintype.card_fin]

theorem strip_eval {R : Type*} [CommRing R] {d : ℕ} (M : Sq d R[X]) :
    (M.map Polynomial.divX).det.eval 0=(M.map (fun p => p.coeff 1)).det := by
  change (evalRingHom 0) _=_
  rw [(evalRingHom (0:R)).map_det]
  congr 1; funext i j; change (M i j).divX.eval 0=_
  rw [←coeff_zero_eq_eval_zero,coeff_divX]; rfl

private theorem curve_identity {k : Type*} [Field k] [CharP k 2]
    (g : Two →+* k) {d : ℕ} (D : LocalData d) (x : M3 k) :
    let e := cv (g.comp ModFourDC.reduce4) x
    e D.b*(D.S.map e).det=e D.a*(X^3*C x.det) := by
  let e := cv (g.comp ModFourDC.reduce4) x
  have img : (ModFourDC.generic Four 3).map e=((X:k[X]) • x.map C) := by
    funext i j; simp [ModFourDC.generic,e,cv]
  have eqn := congrArg e D.eqn
  rw [map_mul,map_mul,e.map_det,←map_permanent,img] at eqn
  have pp : ((X:k[X]) • x.map C).permanent=X^3*C x.det := by
    rw [←per_char_two x,←map_permanent C]
    simp [ModFourDC.per_three]
  exact eqn.trans (congrArg (e D.a * ·) pp)

theorem cv_det {k : Type*} [Field k] [CharP k 2] (g : Two →+* k)
    {d : ℕ} (D : LocalData d) (x : M3 k) :
    ∃ b a p : k[X], b.eval 0=1 ∧ a.eval 0=1 ∧
    p.eval 0=(tangent (g.comp ModFourDC.reduce4) D.S x).det ∧
    X^d*(b*p)=X^3*(a*C x.det) := by
  let f := g.comp ModFourDC.reduce4
  let e := cv f x
  let M := D.S.map e
  have hzero (i j) : (M i j).coeff 0=0 := by
    change (cv f x (D.S i j)).coeff 0=_
    rw [(jets f _ _).1,zv,show atZero (D.S i j)=0 from congrFun (congrFun D.zero i) j,map_zero]
  have eqn := curve_identity g D x
  refine ⟨e D.b,e D.a,(M.map Polynomial.divX).det,?_,?_,?_,?_⟩
  · rw [←coeff_zero_eq_eval_zero]; exact (jets f _ _).1.trans (by rw [zv,D.ub,map_one])
  · rw [←coeff_zero_eq_eval_zero]; exact (jets f _ _).1.trans (by rw [zv,D.ua,map_one])
  · rw [strip_eval]; congr 1; funext i j; exact (jets f _ _).2
  · change e D.b*M.det=_ at eqn
    rw [factorX M hzero] at eqn
    linear_combination eqn

theorem local_le_three {d : ℕ} (D : LocalData d) : d≤3 := by
  obtain ⟨b,a,p,hb,ha,hp,e⟩ := cv_det (RingHom.id Two) D (1 : M3 Two)
  by_contra! hd
  have h := congrArg (fun p : Two[X] => p.coeff 3) e
  simp [coeff_X_pow_mul',show ¬d≤3 by omega,coeff_zero_eq_eval_zero,ha] at h

theorem det_rank_drop {k : Type*} [Field k] {n : ℕ} (A : Sq n k) (h : A.det=0) : A.rank < n := by
  have zz := (rank_order A 1).mp (fun y => by
    rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]
    change (evalRingHom (0:k)) _=_
    rw [(evalRingHom (0:k)).map_det]
    change ((line A y).map (evalRingHom 0)).det=0
    rw [eval_line]; simpa using h)
  simp only [Fintype.card_fin] at zz
  omega

theorem local_two_false (D : LocalData 2) : False := by
  let k := AlgebraicClosure Two
  let g := algebraMap Two k
  let T := tangent (g.comp ModFourDC.reduce4) D.S
  have cancel (x : M3 k) := cv_det g D x
  have rangeBad (x : M3 k) : (T x).rank ≤ 1 := by
    obtain ⟨b,a,p,hb,ha,hp,e⟩ := cancel x
    have h := congrArg (fun p : k[X] => p.coeff 2) e
    simp [coeff_X_pow_mul',coeff_zero_eq_eval_zero,hb,hp] at h
    exact Nat.le_of_lt_succ (det_rank_drop _ h)
  have kerBad (x : M3 k) (hx : T x=0) : x.rank ≤2 := by
    let f := g.comp ModFourDC.reduce4
    let e := cv f x
    let M := D.S.map e
    have z (i j) : (M i j).coeff 0=0 := by
      exact (jets f _ _).1.trans (by rw [zv,show atZero (D.S i j)=0 from congrFun (congrFun D.zero i) j,map_zero])
    have v (i j) : ((M i j).divX).coeff 0=0 := by
      rw [coeff_divX]; exact (jets f _ _).2.trans (congrFun (congrFun hx i) j)
    have dv : (X:k[X])^4 ∣ M.det := by
      rw [factorX M z,factorX (M.map Polynomial.divX) v]
      exact ⟨((M.map Polynomial.divX).map Polynomial.divX).det,by ring⟩
    have eqn := curve_identity g D x
    have divi : X^4 ∣ e D.a*(X^3*C x.det) := eqn ▸ dvd_mul_of_dvd_right dv _
    obtain ⟨q,hq⟩ := divi
    have hh := congrArg (fun p : k[X] => p.coeff 3) hq
    have ha : (e D.a).eval 0=1 := by rw [←coeff_zero_eq_eval_zero]; exact (jets f _ _).1.trans (by rw [zv,D.ua,map_one])
    rw [show e D.a*(X^3*C x.det)=X^3*(e D.a*C x.det) by ring] at hh
    simp [coeff_X_pow_mul',coeff_zero_eq_eval_zero,ha] at hh
    exact Nat.le_of_lt_succ (det_rank_drop _ hh)
  have rr := bounded_space (LinearMap.range T) 1 (fun x ⟨y,hy⟩ => hy ▸ rangeBad y)
  have kk := bounded_space (LinearMap.ker T) 2 kerBad
  have total := T.finrank_range_add_finrank_ker
  change finrank k (LinearMap.range T)+finrank k (LinearMap.ker T)=finrank k (Sq 3 k) at total
  have dim : finrank k (Sq 3 k)=9 := by simp [Module.finrank_matrix]
  rw [dim] at total
  have abs : (9:ℕ)≤2*1+3*2 := total ▸ Nat.add_le_add rr kk
  omega

theorem local_three_det {k : Type*} [Field k] [CharP k 2] (g : Two →+* k)
    (D : LocalData 3) (x : M3 k) : (tangent (g.comp ModFourDC.reduce4) D.S x).det=x.det := by
  obtain ⟨b,a,p,hb,ha,hp,e⟩ := cv_det g D x
  have hh := congrArg (fun p : k[X] => p.coeff 3) e
  simpa [coeff_X_pow_mul',coeff_zero_eq_eval_zero,ha,hb,hp] using hh

end
end DCAudit
