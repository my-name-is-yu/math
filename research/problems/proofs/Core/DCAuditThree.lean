import Core.DCAuditLift
namespace DCAudit
noncomputable section
open Matrix MvPolynomial

/-- Every polynomial determinantal lift of the ternary permanent has a regular
origin after reduction, even before restricting the degrees of the entries. -/
theorem three_origin {m : ℕ} (M : Sq m Poly4) (eqn : M.det=(ModFourDC.generic Four 3).permanent) :
    m-(M.map atZero).rank≤1 := by
  obtain ⟨D⟩ := local_data M eqn
  generalize m-(M.map atZero).rank=d at D ⊢
  have bound := local_le_three D
  by_contra! bad
  rcases (by omega : d=2 ∨ d=3) with rfl|rfl
  · exact local_two_false D
  · exact local_three_false D

/-- The sharp bound at N=3, requiring no geometric dichotomy. -/
theorem three_exact : ModFourDC.HasSize (ModFourDC.generic Four 3).permanent 7 ∧
    ∀ m,ModFourDC.HasSize (ModFourDC.generic Four 3).permanent m → 7 ≤ m := by
  let : Fact (1<4) := ⟨by decide⟩
  refine ⟨ModFourDC.seven_witness,?_⟩
  intro m ⟨M,aff,eqn⟩
  let k := AlgebraicClosure Two
  let g := algebraMap Two k
  let f := g.comp ModFourDC.reduce4
  obtain ⟨A,F,he⟩ := affine_pencil M aff f
  have rr (x : M3 k) : (A+F x).det=x.det := by
    let ev := eval₂Hom f (fun p : Vars => x p.1 p.2)
    have hg : (ModFourDC.generic Four 3).map ev=x := by ext; simp [ModFourDC.generic,ev]
    rw [he]; change (M.map ev).det=x.det
    calc (M.map ev).det=ev M.det := (ev.map_det M).symm
         _=_ := by rw [eqn,←map_permanent,hg,per_char_two]
  have base : A=(M.map atZero).map g := by
    have h := he 0
    simp only [map_zero,add_zero] at h
    rw [h]
    funext i j
    change eval₂Hom f (fun _ : Vars => 0) (M i j)=g (atZero (M i j))
    rw [atZero_eq,eval₂Hom_zero']; rfl
  exact regular_origin (by decide : 3≤3) (flanders 3) A F rr
    (by rw [base,rank_extend]; exact three_origin M eqn)

end
end DCAudit
