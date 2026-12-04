import Core.DCHessianJet
import Core.DCHessianRing
namespace DCHessian
noncomputable section
open Matrix Polynomial Finset ModFourGrowth
variable {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}

def opt (k : ℕ) : Border k ≃ Option (Fin k) where
  toFun := Sum.elim some (fun _=>none)
  invFun := Option.elim' (.inr 0) Sum.inl
  left_inv x := by rcases x with i|j; · rfl
                   · fin_cases j; rfl
  right_inv x := by cases x <;> rfl

theorem per_same {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (A : Mat β R) (e : α ≃ β) : (A.submatrix e e).permanent=A.permanent := by
  unfold Matrix.permanent; apply Fintype.sum_equiv e.permCongr; intro σ
  apply Fintype.prod_equiv e; intro i; simp [Equiv.permCongr_apply]

def insertBlock (Y : Mat (Fin k) R) : Mat (Border k) R := fromBlocks Y 0 0 0
def lastBlock (a : R) : Mat (Border k) R := fromBlocks 0 0 0 (!![a])
def left (w : Fin k → R) : Mat (Border k) R :=
  fromBlocks 1 0 (Matrix.of (fun _ i => w i)) 1
def right (k : ℕ) : Mat (Border k) R :=
  fromBlocks 1 (Matrix.of (fun _ _ => 1)) 0 1
def wrap (w : Fin k → R) (H : Mat (Border k) R) := left w*H*right k
def point (w : Fin k → R) := wrap w (base k)+lastBlock (-2*∑ i,w i)

theorem corrected_block (w : Fin k → R) (T : Mat (Fin k) R) :
    (corrected w T).submatrix (opt k) (opt k)=wrap w (insertBlock T)+lastBlock (-2*∑ i,w i) := by
  unfold wrap left right insertBlock
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero]
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j
  · simp [opt,corrected,dependent,addRow,lastBlock,Matrix.single]
  · fin_cases j; simp [opt,corrected,dependent,addRow,lastBlock,Matrix.single,Matrix.mul_apply]
  · fin_cases i; simp [opt,corrected,dependent,addRow,lastBlock,Matrix.single,Matrix.mul_apply]
  · fin_cases i; fin_cases j
    simp [opt,corrected,dependent,addRow,lastBlock,Matrix.single,Matrix.mul_apply,mul_sum]
    rw [sum_comm]

theorem wrap_add (w : Fin k → R) (U V : Mat (Border k) R) :
    wrap w (U+V)=wrap w U+wrap w V := by simp [wrap,Matrix.mul_add,Matrix.add_mul]

theorem wrap_map (f : R →+* S) (w : Fin k → R) (Y : Mat (Border k) R) :
    (wrap w Y).map f=wrap (f ∘ w) (Y.map f) := by
  have hl : (left w).map f=left (f ∘ w) := by
    ext (i|i) (j|j) : 2 <;> simp [left,Matrix.map_apply,Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all
  have hr : (right k : Mat (Border k) R).map f=right k := by
    ext (i|i) (j|j) : 2 <;> simp [right,Matrix.map_apply,Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all
  simp only [wrap,Matrix.map_mul (f:=f),hl,hr]

theorem insert_map (f : R →+* S) (Y : Mat (Fin k) R) :
    (insertBlock Y).map f=insertBlock (Y.map f) := by
  ext (i|i) (j|j) : 2 <;> simp [insertBlock,Matrix.map_apply]

theorem last_map (f : R →+* S) (a : R) :
    (lastBlock a : Mat (Border k) R).map f=lastBlock (f a) := by
  ext (i|i) (j|j) : 2 <;> simp [lastBlock,Matrix.map_apply] <;> fin_cases i <;> fin_cases j <;> rfl

theorem base_map (f : R →+* S) : (base k : Mat (Border k) R).map f=base k := by
  ext (i|i) (j|j) : 2 <;> simp [base,Matrix.map_apply,Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all

theorem wrap_line (w : Fin k → R) (A H : Mat (Border k) R) :
    line (wrap w A) (wrap w H)=wrap (Polynomial.C ∘ w) (line A H) := by
  unfold line; rw [wrap_map C,wrap_map C]; simp only [wrap,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem unipotent (w : Fin k → R) (A : Mat (Border k) R) : (wrap w A).det=A.det := by
  simp [wrap,left,right,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁]

theorem point_red (w : Fin k → Ring4) : (point w).map red=wrap (red ∘ w) (base k) := by
  have z : red 2=0 := (map_ofNat _ _).trans (CharP.cast_eq_zero Fld 2)
  have h : (lastBlock (0:Fld) : Mat (Border k) Fld)=0 := by
    ext (i|i) (j|j) : 2 <;> simp [lastBlock] <;> fin_cases i <;> fin_cases j <;> rfl
  simp [point,Matrix.map_add _ red.map_add,wrap_map,base_map,last_map,z,h]

theorem per_eq_det {T : Type*} [CommRing T] [CharP T 2] {α : Type*} [Fintype α] [DecidableEq α] (A : Mat α T) : A.permanent=A.det := by
  rw [permanent_det_odd,show (2:T)=0 from CharP.cast_eq_zero T 2,zero_mul,add_zero]

theorem input_reduced (w : Fin k → Ring4) (Y : Mat (Border k) Ring4) :
    red (perQ (point w) (wrap w Y))=quad (Y.map red) := by
  rw [perQ_map,point_red,wrap_map]; unfold perQ
  rw [wrap_line,per_eq_det,unipotent]; exact normal_quad _

/-- The entire line in a pure internal direction lies in the corrected arrow slice. -/
theorem internal_line (w : Fin k → R) (Y : Mat (Fin k) R) :
    line (point w) (wrap w (insertBlock Y))=
    (corrected (C ∘ w) (line 1 Y)).submatrix (opt k) (opt k) := by
  rw [corrected_block]
  have ins : insertBlock (line 1 Y)=line (base k) (insertBlock Y) := by
    ext (i|i) (j|j) : 2 <;> simp [insertBlock,line,base,Matrix.map_apply,Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all
  rw [ins,←wrap_line]
  simp only [line,point,Matrix.map_add _ C.map_add,last_map,map_mul,map_neg,map_ofNat,map_sum]
  simp [Function.comp_def]; abel

theorem point_zero {l : ℕ} (w : Fin (l+1) → Ring4) : (point w).permanent=0 := by
  have eqn := corrected_block w (1:Mat (Fin (l+1)) Ring4)
  change (corrected w 1).submatrix _ _=point w at eqn
  rw [←eqn,per_same,arrow_permanent four_zero]
  apply (show 2*halfMinors w 1=2*0 from two_equal (by
    rw [reduce_halfMinors, map_zero, Matrix.map_one _ red.map_zero red.map_one]
    simp [halfBorder,Matrix.one_apply,apply_ite,ite_pow])).trans
  simp

theorem point_smooth {l : ℕ} (w : Fin (l+1) → Ring4) :
    red ((line (point w) (wrap w (lastBlock 1))).permanent.coeff 1)≠0 := by
  rw [←coeff_map]; change ((Polynomial.mapRingHom red) _).coeff 1≠0
  rw [←DCAudit.map_permanent,line_map,point_red,wrap_map,last_map,map_one,wrap_line,per_eq_det,unipotent]
  have eqn : line (base (l+1) : Mat (Border (l+1)) Fld) (lastBlock 1)=
      fromBlocks (1 : Mat (Fin (l+1)) Fld[X]) 0 0 (!![X]) := by
    ext (i|i) (j|j) : 2 <;> simp [line,base,lastBlock,Matrix.map_apply,Matrix.one_apply,apply_ite] <;> first | (fin_cases i; fin_cases j; simp) | (split_ifs <;> simp_all)
  rw [eqn,det_fromBlocks_zero₁₂,det_one,one_mul,det_fin_one]; simp
end
end DCHessian
