import Core.DCHessianEven
namespace DCHessian
noncomputable section
open Matrix Polynomial Finset ModFourGrowth
variable {k l : ℕ} {R : Type*} [CommRing R]

/-- Coordinates of the two linear factors of each of the m products in
the smooth determinant's quadratic part. -/
def first (Y : Mat (Border k) R) : Border k → R :=
  Sum.elim (fun i => -Y (.inr 0) (.inl i)) (fun _ => (inner Y).trace)
def second (Y : Mat (Border k) R) : Border k → R :=
  Sum.elim (fun i => Y (.inl i) (.inr 0)) (fun _ => corner Y)

theorem quad_pair (Y : Mat (Border k) R) : quad Y=first Y ⬝ᵥ second Y := by
  simp [first,second,dotProduct,Fintype.sum_sum_type,quad,mul_comm]; ring
theorem first_add (Y Z : Mat (Border k) R) : first (Y+Z)=first Y+first Z := by
  ext (i|i) <;> simp [first,inner,Matrix.submatrix_add,trace_add,add_comm]
theorem second_add (Y Z : Mat (Border k) R) : second (Y+Z)=second Y+second Z := by
  ext (i|i) <;> simp [second,corner]

theorem pair_polar (Y Z : Mat (Border k) R) :
    polar quad Y Z=first Y ⬝ᵥ second Z+first Z ⬝ᵥ second Y := by
  simp only [polar,quad_pair,first_add,second_add,add_dotProduct,dotProduct_add]; ring

theorem reduced_pair (w : Fin k → Ring4) (Y Z : Mat (Border k) Ring4) :
    red (polar (perQ (point w)) (wrap w Y) (wrap w Z)) =
    first (Y.map red) ⬝ᵥ second (Z.map red)+first (Z.map red) ⬝ᵥ second (Y.map red) := by
  rw [←pair_polar,polar,polar,map_sub,map_sub,←wrap_add,input_reduced,input_reduced,input_reduced,Matrix.map_add _ red.map_add]

abbrev Pivot (l : ℕ) := Border (l+1)
abbrev UnitsDir (l : ℕ) := Pivot l ⊕ Pivot l

def lo : Pivot l → Mat (Pivot l) R
  | .inl i => single (.inr 0) (.inl i) (-1)
  | .inr _ => single (.inl 0) (.inl 0) 1
def hi : Pivot l → Mat (Pivot l) R
  | .inl i => single (.inl i) (.inr 0) 1
  | .inr _ => single (.inr 0) (.inr 0) 1
def axis (i : UnitsDir l) : Mat (Pivot l) R := i.elim lo hi

private theorem project_single (i j : Pivot l) (a : R) :
    inner (single i j a)=
      (match i,j with
        | .inl p,.inl q => single p q a
        | _,_ => 0) := by
  rcases i with p|p <;> rcases j with q|q <;> ext x y : 1 <;> simp [inner,Matrix.single_apply]

private theorem singles (p : Pivot l) :
    first (lo p : Mat (Pivot l) R)=Pi.single p 1 ∧ second (lo p : Mat (Pivot l) R)=0 ∧
    first (hi p : Mat (Pivot l) R)=0 ∧ second (hi p : Mat (Pivot l) R)=Pi.single p 1 := by
  rcases p with i|i
  · refine ⟨?_,?_,?_,?_⟩ <;> ext (j|j) <;>
      simp [lo,hi,first,second,corner,project_single,Matrix.single_apply,Pi.single_apply,eq_comm] <;>
      split_ifs <;> simp_all
  · fin_cases i
    refine ⟨?_,?_,?_,?_⟩ <;> ext (j|j) <;>
      simp [lo,hi,first,second,corner,project_single,Matrix.single_apply,Pi.single_apply,eq_comm] <;>
      try fin_cases j <;> simp

theorem axis_map (p : UnitsDir l) : (axis p : Mat (Pivot l) Ring4).map red=axis p := by
  rcases p with (i|i)|(i|i) <;> ext a b : 1 <;>
    simp [axis,lo,hi,Matrix.map_apply,Matrix.single_apply,apply_ite]

private theorem dot_single (p q : Pivot l) :
    (Pi.single p (1:R)) ⬝ᵥ (Pi.single q 1) = if p=q then 1 else 0 := by simp [dotProduct,Pi.single_apply,ite_mul,eq_comm]

def swapAxis (l : ℕ) : Equiv.Perm (UnitsDir l) := Equiv.sumComm _ _

theorem axis_gram (w : Fin (l+1) → Ring4) (p q : UnitsDir l) :
    red (polar (perQ (point w)) (wrap w (axis p)) (wrap w (axis q)))=
      if p=swapAxis l q then 1 else 0 := by
  rw [reduced_pair,axis_map,axis_map]
  rcases p with p|p <;> rcases q with q|q <;>
    simp [axis,swapAxis,(singles (R:=Fld) p).1,(singles (R:=Fld) p).2.1,(singles (R:=Fld) p).2.2.1,
      (singles (R:=Fld) p).2.2.2,(singles (R:=Fld) q).1,(singles (R:=Fld) q).2.1,
      (singles (R:=Fld) q).2.2.1,(singles (R:=Fld) q).2.2.2,dot_single,Pi.single_apply,eq_comm]

private theorem radicals (p : Off (Fin (l+1))) :
    first (insertBlock ((offDir p).map red))=0 ∧ second (insertBlock ((offDir p).map red))=0 := by
  constructor <;> ext (i|i) <;> simp [first,second,corner,inner,insertBlock,Matrix.trace,Matrix.diag_apply,Matrix.map_apply,off_diag]

theorem cross_zero (w : Fin (l+1) → Ring4) (p : UnitsDir l) (q : Off (Fin (l+1))) :
    red (polar (perQ (point w)) (wrap w (axis p)) (wrap w (insertBlock (offDir q))))=0 ∧
    red (polar (perQ (point w)) (wrap w (insertBlock (offDir q))) (wrap w (axis p)))=0 := by
  simp [reduced_pair,insert_map,(radicals q).1,(radicals q).2]
end
end DCHessian
