import Core.DCAuditTangent
namespace DCAudit
noncomputable section
open Polynomial Matrix Module Finset

private theorem matrix_zero {k : Type*} [Field k] {n : ℕ} (A : Sq n k) (h : A.rank=0) : A=0 := by
  have bot : LinearMap.range A.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp h
  have hz : A.mulVecLin=0 := LinearMap.range_eq_bot.mp bot
  apply Matrix.toLin'.injective
  change A.mulVecLin=(0:Sq n k).mulVecLin
  rw [hz]; simp

private theorem det_inj {k : Type*} [Field k] [Infinite k]
    (T : M3 k →ₗ[k] M3 k) (rep : ∀ x,(T x).det=x.det) : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have lines := rep_lines (0:M3 k) T 1 (by simpa using rep) x
  have h := (rank_order x 3).mp (fun y => by
    have eqn := lines y
    rw [hx,zero_add] at eqn
    simp only [map_one,one_mul] at eqn
    rw [←eqn]; exact (rank_order (0:M3 k) 3).mpr (by simp) _)
  simp only [Fintype.card_fin] at h
  exact matrix_zero _ (by omega)

private theorem ones_rank {k : Type*} [Field k] : (ModFourDC.ones k 3).rank ≤ 1 := by
  let B : Matrix (Fin 3) (Fin 1) k := of fun _ _ => 1
  let C' : Matrix (Fin 1) (Fin 3) k := of fun _ _ => 1
  have eqn : ModFourDC.ones k 3=B*C' := by ext; simp [Matrix.mul_apply,B,C',ModFourDC.ones]
  rw [eqn]
  simpa using (rank_mul_le_left B C').trans B.rank_le_card_width

theorem tangent_two (D : LocalData 3) : Function.Surjective (tangent ModFourDC.reduce4 D.S) ∧
    ((tangent ModFourDC.reduce4 D.S) (ModFourDC.ones Two 3)).rank≤1 := by
  let k := AlgebraicClosure Two
  let g := algebraMap Two k
  let T := tangent (g.comp ModFourDC.reduce4) D.S
  have rep := local_three_det g D
  have inj := det_inj T rep
  have inj2 : Function.Injective (tangent ModFourDC.reduce4 D.S) := by
    intro x y eqn
    have mm := congrArg (fun u : M3 Two => u.map g) eqn
    rw [tangent_map,tangent_map] at mm
    have ee := inj mm
    funext i j
    exact g.injective (congrFun (congrFun ee i) j)
  refine ⟨LinearMap.surjective_of_injective inj2,?_⟩
  let u := ModFourDC.ones Two 3
  let v := u.map g
  have hv : v.rank ≤ 1 := by rw [rank_extend]; exact ones_rank
  have sur := LinearMap.surjective_of_injective inj
  have lines := rep_lines (0:M3 k) T 1 (by simpa using rep) v
  have hh := (rank_order (T v) 2).mp (fun y => by
    obtain ⟨z,rfl⟩ := sur y
    have eqn := lines z
    simp only [zero_add,map_one,one_mul] at eqn
    rw [eqn]; exact (rank_order v 2).mpr (by simp only [Fintype.card_fin]; omega) _)
  rw [←rank_extend g ((tangent ModFourDC.reduce4 D.S) u),tangent_map]
  simp only [Fintype.card_fin] at hh
  change (T v).rank ≤ 1
  omega

private theorem evalTwo (p : Four[X]) :
    p.eval 2=p.coeff 0+2*p.coeff 1 := by
  have h := congrArg (Polynomial.eval (2:Four)) (X_mul_divX_add p)
  have hh := congrArg (Polynomial.eval (2:Four)) (X_mul_divX_add p.divX)
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_divX] at h hh
  rw [←h,←hh]; ring_nf; simp [show (4:Four)=0 by decide]

/-- The polynomial image along an affine line with even translation and slope all ones. -/
def testLine (V : M3 Four) : Poly4 →+* Four[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (2*V i.1 i.2)+X)

private theorem base_val (V : M3 Four) (p : Poly4) :
    (testLine V p).eval 0 = zval (RingHom.id Four) p+2*grad (RingHom.id Four) p V := by
  have h : (evalRingHom (0:Four)).comp (testLine V)=
      (evalRingHom (2:Four)).comp (cv (RingHom.id Four) V) := by
    apply MvPolynomial.ringHom_ext'
    · ext x; simp [cv,testLine]
    · intro i; simp [cv,testLine]; ring
  have eqn := DFunLike.congr_fun h p
  change (testLine V p).eval 0=(cv (RingHom.id Four) V p).eval 2 at eqn
  rw [eqn,evalTwo,(jets _ _ _).1,(jets _ _ _).2]

private theorem lift_base (D : LocalData 3) :
    ∃ V : M3 Four, ∀ i j,(testLine V (D.S i j)).eval 0=0 := by
  let f := ModFourDC.reduce4
  let z (i j : Fin 3) := zval (RingHom.id Four) (D.S i j)
  have even (i j) : f (z i j)=0 := by
    change (f.comp MvPolynomial.constantCoeff) (D.S i j)=0
    rw [←atZero_eq]; exact congrFun (congrFun D.zero i) j
  let W : M3 Two := fun i j => ((z i j).val/2:ℕ)
  obtain ⟨v,hv⟩ := (tangent_two D).1 W
  let V : M3 Four := fun i j => ((v i j).val:ℕ)
  have red : V.map f=v := by funext i j; exact (by decide : ∀ a : Two,ModFourDC.reduce4 ((a.val:ℕ):Four)=a) _
  have tmap := tangent_map (RingHom.id Four) f D.S V
  rw [RingHom.comp_id,red,hv] at tmap
  refine ⟨V,fun i j => ?_⟩
  rw [base_val]
  have h := congrFun (congrFun tmap i) j
  change f (grad (RingHom.id Four) (D.S i j) V)=((z i j).val/2:ℕ) at h
  exact (by decide : ∀ a b : Four, ModFourDC.reduce4 a=0 →
    ModFourDC.reduce4 b=((a.val/2:ℕ):Two) → a+2*b=0) _ _ (even i j) h

private theorem reduce_line (V : M3 Four) (p : Poly4) :
    (testLine V p).map ModFourDC.reduce4=cv ModFourDC.reduce4 (ModFourDC.ones Two 3) p := by
  have h : (Polynomial.mapRingHom ModFourDC.reduce4).comp (testLine V)=
      cv ModFourDC.reduce4 (ModFourDC.ones Two 3) := by
    apply MvPolynomial.ringHom_ext'
    · ext x; simp [cv,testLine]
    · intro i; simp [cv,testLine,ModFourDC.ones,show ModFourDC.reduce4 2=0 by decide]
  exact DFunLike.congr_fun h p

private theorem permanent_line (V : M3 Four) :
    ((ModFourDC.generic Four 3).map (testLine V)).permanent=2*X^3 := by
  rw [ModFourDC.per_three]
  simp [ModFourDC.generic,testLine,Polynomial.C_mul]
  rw [Polynomial.C_ofNat]
  ring_nf
  have four : (4:Four[X])=0 := by rw [←Polynomial.C_ofNat]; exact (congrArg C (by decide : (4:Four)=0)).trans (map_zero _)
  have eight : (8:Four[X])=0 := by rw [←Polynomial.C_ofNat]; exact (congrArg C (by decide : (8:Four)=0)).trans (map_zero _)
  have six : (6:Four[X])=2 := by rw [←Polynomial.C_ofNat,←Polynomial.C_ofNat 2]; exact congrArg C (by decide : (6:Four)=2)
  simp [four,eight,six]

theorem local_three_false (D : LocalData 3) : False := by
  obtain ⟨V,zero⟩ := lift_base D
  let e := testLine V
  let M := D.S.map e
  let B : M3 Four := M.map (fun p => p.coeff 1)
  have eqn := congrArg e D.eqn
  rw [map_mul,map_mul,e.map_det,←map_permanent,permanent_line V] at eqn
  have hz (i j) : (M i j).coeff 0=0 := by rw [coeff_zero_eq_eval_zero]; exact zero i j
  change e D.b*M.det=e D.a*_ at eqn
  rw [factorX M hz] at eqn
  have ee := congrArg (fun p : Four[X] => p.coeff 3) eqn
  rw [show e D.b*(X^3*(M.map Polynomial.divX).det)=X^3*(e D.b*(M.map Polynomial.divX).det) by ring,
    show e D.a*(2*X^3)=X^3*(2*e D.a) by ring] at ee
  simp only [coeff_X_pow_mul',le_refl,if_true,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_ofNat,strip_eval] at ee
  change (e D.b).eval 0*B.det=2*(e D.a).eval 0 at ee
  have unit (p : Poly4) (hp : atZero p=1) : ModFourDC.reduce4 ((e p).eval 0)=1 := by
    rw [base_val]; simpa [zval,atZero_eq,show ModFourDC.reduce4 2=0 by decide] using hp
  have ea := unit _ D.ua
  have eb := unit _ D.ub
  have bh : B.det=2 := (by decide : ∀ a b c : Four, ModFourDC.reduce4 a=1 →
    ModFourDC.reduce4 b=1 → b*c=2*a → c=2) _ _ _ ea eb ee
  have red : B.map ModFourDC.reduce4=tangent ModFourDC.reduce4 D.S (ModFourDC.ones Two 3) := by
    funext i j
    have hh := congrArg (fun p : Two[X] => p.coeff 1) (reduce_line V (D.S i j))
    change ModFourDC.reduce4 ((testLine V (D.S i j)).coeff 1)=grad ModFourDC.reduce4 (D.S i j) _
    simpa [Polynomial.coeff_map,(jets _ _ _).2] using hh
  have low := (tangent_two D).2
  rw [←red] at low
  have defect := ModFourDC.bad_point B (by decide) bh
  unfold DeterminantImage.defect at defect
  omega

end
end DCAudit
