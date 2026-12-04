import PermanentScalar

noncomputable section
namespace PermanentMod.Border
open Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]

def prefixRows (A : Square N R) (j : ℕ) : Square N R := of fun i c => if i.val<j then A i c else 0

def neumann (A : Square N R) (z : R) (m : ℕ) : Square N R :=
  ∑ i ∈ range m, (-(z • A))^i

theorem neumann_ok (A : Square N R) {z : R} {m : ℕ} (hz : z^m=0) :
    (1+z • A)*neumann A z m=1 := by
  have nil : (-(z • A))^m=0 := by rw [neg_pow,_root_.smul_pow,hz,zero_smul,mul_zero]
  simpa [neumann,nil] using mul_neg_geom_sum (-(z • A)) m

theorem horner (A : Square N R) (z : R) (m : ℕ) :
    neumann A z (m+1)=1-(z • A)*neumann A z m := by
  rw [neumann,sum_range_succ',pow_zero,neumann]
  simp_rw [pow_succ']; rw [←mul_sum,neg_mul]; abel

def bordered (A : Square N R) (z : R) (j : ℕ) := 1+z • prefixRows A j
def col (r : Fin N) : Matrix (Fin N) (Fin 1) R := of fun i _ => if i=r then 1 else 0
def row (A : Square N R) (z : R) (r : Fin N) : Matrix (Fin 1) (Fin N) R := of fun _ c => z*A r c

theorem advance (A : Square N R) (z : R) (r : Fin N) :
    bordered A z (r.val+1) = bordered A z r.val + col r*row A z r := by
  ext i c
  by_cases e : i=r
  · subst r; simp [bordered,prefixRows,col,row,Matrix.mul_apply]
  ·
    simp [bordered,prefixRows,col,row,Matrix.mul_apply,e,le_iff_lt_or_eq,Fin.val_ne_of_ne e]

def pivot (A : Square N R) (z : R) (m : ℕ) (r : Fin N) :=
  1+∑ i, z*A r i * neumann (prefixRows A r.val) z m i r

theorem det_step (A : Square N R) (z : R) {m : ℕ} (hz : z^m=0) (r : Fin N) :
    (bordered A z (r.val+1)).det = (bordered A z r.val).det * pivot A z m r := by
  let B := bordered A z r.val
  let U := neumann (prefixRows A r.val) z m
  have inv : B*U=1 := neumann_ok _ hz
  have one : B.det*U.det=1 := by rw [←det_mul,inv,det_one]
  rw [advance]
  change (B+col r*row A z r).det=B.det*_
  calc _ = B.det*((B+col r*row A z r)*U).det := by rw [det_mul,mul_left_comm,one,mul_one]
       _ = B.det*((1:Square 1 R)+(row A z r*U)*col r).det := by rw [add_mul,inv,Matrix.mul_assoc,det_one_add_mul_comm]
       _ = _ := by
         congr 1
         rw [det_fin_one]
         simp [pivot,col,row,Matrix.mul_apply,U]

theorem determinant (A : Square N R) (z : R) {m : ℕ} (hz : z^m=0) :
    (1+z • A).det = ∏ r, pivot A z m r := by
  have all (j : ℕ) (hj : j≤N) : (bordered A z j).det =
      ∏ r : Fin N with r.val<j, pivot A z m r := by
    induction j with
    | zero => simp [bordered,show prefixRows A 0=0 by ext; simp [prefixRows]]
    | succ j ih =>
      let r : Fin N := ⟨j,by omega⟩
      rw [det_step A z hz r,ih (by omega)]
      have e : (univ.filter fun i : Fin N => i.val<j+1)=insert r (univ.filter fun i : Fin N => i.val<j) := by
        ext i; simp [r,Fin.ext_iff]; omega
      rw [e,prod_insert (by simp [r]),mul_comm]
  have endM : prefixRows A N=A := by ext i j; simp [prefixRows]
  simpa [bordered,endM] using all N le_rfl

end PermanentMod.Border
