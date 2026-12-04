import Core.DCAuditBounded
import Core.Cumulant
namespace DCAudit
noncomputable section
open Matrix Finset MvPolynomial
variable {ι R k l : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field l]

theorem affine_coefficients (p : MvPolynomial ι R) (h : p.totalDegree≤1) :
    p=C (p.coeff 0)+∑ j,C (p.coeff (Finsupp.single j 1))*X j := by
  classical
  ext v
  simp only [coeff_add,coeff_sum,coeff_C_mul,coeff_X,coeff_C,mul_ite,mul_one,mul_zero]
  by_cases z : v=0
  · subst v; simp
  rw [if_neg (Ne.symm z),zero_add]
  by_cases s : ∃ j,v=Finsupp.single j 1
  · obtain ⟨j,rfl⟩ := s
    rw [sum_eq_single j]; · simp
    · intro b _ hb
      rw [if_neg (by intro eqn; have hz := DFunLike.congr_fun eqn j; simp [hb] at hz)]
    · simp
  · rw [sum_eq_zero (fun j _ => if_neg (fun e => s ⟨j,e.symm⟩))]
    by_contra hp
    have le := (MvPolynomial.le_totalDegree (mem_support_iff.mpr hp)).trans h
    have nz : v.sum (fun _ a => a) ≠ 0 := (Finsupp.degree_eq_zero_iff v).not.mpr z
    exact s ((Finsupp.sum_eq_one_iff v).mp (by omega))

theorem rank_extend {n : ℕ} (f : k →+* l) (A : Sq n k) : (A.map f).rank=A.rank := by
  classical
  obtain ⟨L,R,v,h⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  let P := (L.map TransvectionStruct.toMatrix).prod
  let Q := (R.map TransvectionStruct.toMatrix).prod
  have hp : P.det=1 := TransvectionStruct.det_toMatrix_prod _
  have hq : Q.det=1 := TransvectionStruct.det_toMatrix_prod _
  change P*A*Q=diagonal v at h
  have mapd (B : Sq n k) : (B.map f).det=f B.det := (f.map_det B).symm
  have h' := congrArg (fun M : Sq n k => M.map f) h
  simp only [Matrix.map_mul (f:=f),Matrix.diagonal_map (map_zero f)] at h'
  have leq := congrArg Matrix.rank h; have req := congrArg Matrix.rank h'
  simp only [rank_mul_eq_left_of_det_ne_zero Q _ (by simp [hq]),
    rank_mul_eq_right_of_det_ne_zero P _ (by simp [hp]),rank_diagonal] at leq
  simp only [rank_mul_eq_left_of_det_ne_zero (Q.map f) _ (by simp [mapd,hq]),
    rank_mul_eq_right_of_det_ne_zero (P.map f) _ (by simp [mapd,hp]),rank_diagonal] at req
  simpa [leq,Function.comp_def] using req

theorem per_char_two {n : ℕ} [CharP k 2] (A : Sq n k) : A.permanent=A.det := by
  rw [Matrix.det_apply',Matrix.permanent]
  apply sum_congr rfl; intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,CharTwo.neg_eq]

theorem map_permanent {S : Type*} [CommRing S] (f : R →+* S) (A : Mat ι R) :
    (A.map f).permanent=f A.permanent := by simp [Matrix.permanent]

theorem affine_pencil {n m : ℕ} (M : Sq m (MvPolynomial (ModFourDC.Ix n) R))
    (h : ∀ i j,(M i j).totalDegree≤1) (f : R →+* k) :
    ∃ (A : Sq m k) (F : Sq n k →ₗ[k] Sq m k),∀ x,
      A+F x=M.map (eval₂Hom f (fun p => x p.1 p.2)) := by
  let A : Sq m k := fun i j => f ((M i j).coeff 0)
  let F : Sq n k →ₗ[k] Sq m k := {
    toFun x i j := ∑ p : ModFourDC.Ix n,f ((M i j).coeff (Finsupp.single p 1))*x p.1 p.2
    map_add' _ _ := by ext i j; simp [mul_add,sum_add_distrib]; rfl
    map_smul' t x := by funext i j; simp [smul_eq_mul,mul_left_comm]; rw [← Finset.mul_sum]; rfl }
  refine ⟨A,F,?_⟩
  intro x; ext i j
  have eqn := congrArg (eval₂Hom f (fun p : ModFourDC.Ix n => x p.1 p.2)) (affine_coefficients (M i j) (h i j))
  change f ((M i j).coeff 0) + ∑ p : ModFourDC.Ix n, f ((M i j).coeff (Finsupp.single p 1))*x p.1 p.2 = _
  simpa using eqn.symm

private theorem per_relabel {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (A : Mat b R) : (A.submatrix e e).permanent=A.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr; intro σ
  apply Fintype.prod_equiv e; intro i
  simp [Equiv.permCongr_apply]

private theorem bad_witness (n : ℕ) (hn : 3≤n) :
    ∃ x : Sq n (ZMod 4), x.permanent=2 ∧ 2 ≤ n - (x.map ModFourDC.reduce4).rank := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin (3+s) ≃ Fin 3 ⊕ Fin s := finSumFinEquiv.symm
  let a := ModFourDC.ones (ZMod 4) 3
  let b : Mat (Fin 3 ⊕ Fin s) (ZMod 4) := fromBlocks a 0 0 1
  use b.submatrix e e
  constructor
  · rw [per_relabel]
    have pp {i : Type} [Fintype i] [DecidableEq i] (g : i → i → Bool) (V : Mat i (ZMod 4)) :
        Cumulant.D 1 g V=V.permanent := by
      rw [← permanent_transpose V]; simp [Cumulant.D,Matrix.permanent]
    have h := Cumulant.D_block (1:ZMod 4) (fun _ _ => false) (fun _ _ => false) a (1:Sq s (ZMod 4))
    rw [pp (Cumulant.blockOrder _ _) _,pp _ a,pp _ (1:Sq s (ZMod 4)),permanent_one,mul_one] at h
    change b.permanent=2
    exact h.trans (by simp [a,ModFourDC.ones,ModFourDC.per_three]; decide)
  · let B : Matrix (Fin 3 ⊕ Fin s) (Fin 1 ⊕ Fin s) (ZMod 2) := fromBlocks (of fun _ _ => 1) 0 0 1
    let U : Matrix (Fin 1 ⊕ Fin s) (Fin 3 ⊕ Fin s) (ZMod 2) := fromBlocks (of fun _ _ => 1) 0 0 1
    have eqn : b.map ModFourDC.reduce4 = B*U := by
      simp [B,U,fromBlocks_multiply,b,a,ModFourDC.ones]
      ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply,Matrix.one_apply,apply_ite]
    change 2 ≤ 3+s-((b.map ModFourDC.reduce4).submatrix e e).rank
    rw [rank_submatrix,eqn]
    have ub := (rank_mul_le_left B U).trans B.rank_le_card_width
    simp only [Fintype.card_sum,Fintype.card_fin] at ub
    omega

/-- The formal mod-four statement, with the geometric dichotomy as its only
mathematical hypothesis besides the input sizes and the representation. -/
theorem from_dichotomy {n m : ℕ} (hn : 3≤n)
    (geom : Dichotomy (AlgebraicClosure (ZMod 2)) n m)
    (has : ModFourDC.HasSize (ModFourDC.generic (ZMod 4) n).permanent m) : 2*n+1 ≤ m := by
  classical
  let K := AlgebraicClosure (ZMod 2)
  let f : ZMod 2 →+* K := algebraMap _ _
  let g := f.comp ModFourDC.reduce4
  obtain ⟨M,hM,hdet⟩ := has
  obtain ⟨A,F,pencil⟩ := affine_pencil M hM g
  have eval_rep {S : Type} [CommRing S] (h : ZMod 4 →+* S) (x : Sq n S) :
      (M.map (eval₂Hom h (fun p => x p.1 p.2))).det=x.permanent := by
    let ev := eval₂Hom h (fun p : ModFourDC.Ix n => x p.1 p.2)
    have hg : (ModFourDC.generic (ZMod 4) n).map ev=x := by ext; simp [ev,ModFourDC.generic]
    calc (M.map ev).det=ev M.det := (ev.map_det _).symm
         _=ev (ModFourDC.generic (ZMod 4) n).permanent := congrArg ev hdet
         _=_ := (map_permanent ev _).symm.trans (congrArg Matrix.permanent hg)
  have rep (x) : (A+F x).det=x.det := (congrArg Matrix.det (pencil x)).trans ((eval_rep g x).trans (per_char_two x))
  obtain ⟨x,hpx,hcx⟩ := bad_witness n hn
  let xk := (x.map ModFourDC.reduce4).map f
  let B := M.map (eval₂Hom (RingHom.id (ZMod 4)) (fun p => x p.1 p.2))
  have hB : B.det=2 := (eval_rep _ x).trans hpx
  have hm : 0 < m := by
    by_contra! z; obtain rfl := Nat.eq_zero_of_le_zero z
    have e : (1:ZMod 4)=2 := by simpa using hB
    exact (by decide : (1:ZMod 4)≠2) e
  have eqn : A+F xk=(B.map ModFourDC.reduce4).map f := by
    rw [pencil]; ext i j
    change eval₂Hom g (fun p : ModFourDC.Ix n => g (x p.1 p.2)) (M i j)=
      g (eval₂Hom (RingHom.id _) (fun p => x p.1 p.2) (M i j))
    rw [MvPolynomial.map_eval₂Hom,RingHom.comp_id]
  have good := ModFourDC.bad_point B hm hB
  unfold DeterminantImage.defect at good
  have bad : ¬ 2 ≤ m - (A+F xk).rank := by rw [eqn,rank_extend]; omega
  have hxk : 2 ≤ n - xk.rank := by simpa only [xk,rank_extend] using hcx
  rcases geom A F rep with none|all
  · exact size hn A F rep (fun y => by have := none y; omega)
  · exact (bad ((all xk).mpr hxk)).elim

theorem three_under_dichotomy (geom : ∀ m,Dichotomy (AlgebraicClosure (ZMod 2)) 3 m) :
    ModFourDC.HasSize (ModFourDC.generic (ZMod 4) 3).permanent 7 ∧
      ∀ m,ModFourDC.HasSize (ModFourDC.generic (ZMod 4) 3).permanent m → 7 ≤ m := by
  let : Fact (1<4) := ⟨by decide⟩
  exact ⟨ModFourDC.seven_witness,fun m => from_dichotomy (by decide) (geom m)⟩

end
end DCAudit
