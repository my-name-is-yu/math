import Core.DCLadderBase
namespace DCLadder
noncomputable section
open Matrix MvPolynomial DCAudit

/-- Embed a ternary matrix with an identity on the remaining coordinates. -/
def slice {R : Type*} [CommRing R] (s : ℕ) (Y : Sq 3 R) : Sq (3+s) R :=
  let e := (finSumFinEquiv : Fin 3 ⊕ Fin s ≃ Fin (3+s)).symm
  (fromBlocks Y 0 0 (1 : Sq s R)).submatrix e e

theorem slice_per {R : Type*} [CommRing R] (s : ℕ) (Y : Sq 3 R) :
    (slice s Y).permanent=Y.permanent := by
  let e := (finSumFinEquiv : Fin 3 ⊕ Fin s ≃ Fin (3+s)).symm
  have reidx (V : Mat (Fin 3 ⊕ Fin s) R) : (V.submatrix e e).permanent=V.permanent := by
    unfold Matrix.permanent
    apply Fintype.sum_equiv e.permCongr; intro σ
    apply Fintype.prod_equiv e; intro i
    simp [Equiv.permCongr_apply]
  have pp {i : Type} [Fintype i] [DecidableEq i] (g : i → i → Bool) (V : Mat i R) :
      Cumulant.D 1 g V=V.permanent := by
    rw [← permanent_transpose V]; simp [Cumulant.D,Matrix.permanent]
  have hb := Cumulant.D_block (1:R) (fun _ _ => false) (fun _ _ => false) Y (1:Sq s R)
  rw [pp (Cumulant.blockOrder _ _) _,pp _ Y,pp _ (1:Sq s R),permanent_one,mul_one] at hb
  exact (reidx _).trans hb

theorem slice_map {R S : Type*} [CommRing R] [CommRing S] (s : ℕ) (Y : Sq 3 R) (f : R →+* S) :
    (slice s Y).map f=slice s (Y.map f) := by
  let e := (finSumFinEquiv : Fin 3 ⊕ Fin s ≃ Fin (3+s)).symm
  have h : (fromBlocks Y 0 0 (1 : Sq s R)).map f=fromBlocks (Y.map f) 0 0 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all
  exact congrArg (fun V => V.submatrix e e) h

theorem slice_corank {k : Type*} [Field k] (s : ℕ) : 3 ≤ (3+s)-(slice s (0:Sq 3 k)).rank := by
  let b : Matrix (Fin 3 ⊕ Fin s) (Fin s) k := fromRows 0 1
  let u : Matrix (Fin s) (Fin 3 ⊕ Fin s) k := fromCols 0 1
  have prod : fromBlocks (0:Sq 3 k) 0 0 (1:Sq s k)=b*u := by
    rw [show b=fromRows 0 1 from rfl,show u=fromCols 0 1 from rfl,Matrix.fromRows_mul_fromCols]
    simp
  unfold slice; rw [rank_submatrix,prod]
  have bound := (rank_mul_le_left b u).trans b.rank_le_card_width
  simp only [Fintype.card_fin] at bound; omega

/-- Unconditional mod-four lower bound. The corank-three input above which the
output is regular is certified by the three-variable minor specialization. -/
theorem modFour_lower {n m : ℕ} (hn : 3≤n)
    (has : ModFourDC.HasSize (ModFourDC.generic Four n).permanent m) : 2*n+1 ≤ m := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨M,aff,eqn⟩ := has
  let k := AlgebraicClosure Two
  let g := algebraMap Two k
  let f := g.comp ModFourDC.reduce4
  let A₃ := ModFourDC.generic Four 3
  let S := slice s A₃
  let sub := eval₂Hom (MvPolynomial.C : Four →+* Poly4) (fun p : ModFourDC.Ix (3+s) => S p.1 p.2)
  let M₃ := M.map sub
  have input : (ModFourDC.generic Four (3+s)).map sub=S := by ext; simp [ModFourDC.generic,sub]
  have spec : M₃.det=A₃.permanent := by
    change (M.map sub).det=_
    calc _=sub M.det := (sub.map_det M).symm
         _=_ := by rw [eqn,←map_permanent,input]; exact slice_per _ _
  have cert := three_origin M₃ spec
  obtain ⟨A,F,ev⟩ := affine_pencil M aff f
  have rep (x) : (A+F x).det=x.det := by
    let ex := eval₂Hom f (fun p : ModFourDC.Ix (3+s) => x p.1 p.2)
    have hg : (ModFourDC.generic Four (3+s)).map ex=x := by ext; simp [ModFourDC.generic,ex]
    rw [ev]; change (M.map ex).det=_; exact (ex.map_det M).symm.trans (by rw [eqn,←map_permanent,hg,per_char_two])
  let a := slice s (0:Sq 3 k)
  have hzero : A₃.map atZero=(0:Sq 3 Two) := by ext; simp [A₃,ModFourDC.generic,atZero]
  have hs : (S.map atZero).map g=a := by rw [slice_map,hzero,slice_map]; simp [a]
  have bridge : A+F a=(M₃.map atZero).map g := by
    rw [ev]
    funext i j
    have compose : (g.comp atZero).comp sub=eval₂Hom f (fun p : ModFourDC.Ix (3+s) => a p.1 p.2) := by
      apply MvPolynomial.ringHom_ext'
      · ext z; simp [sub,atZero,f]
      · intro x
        simpa [sub] using congrFun (congrFun hs x.1) x.2
    exact (DFunLike.congr_fun compose (M i j)).symm
  apply translated_size a (slice_corank s) A F rep
  rw [bridge,rank_extend]
  exact cert

#print axioms modFour_lower
end
end DCLadder
