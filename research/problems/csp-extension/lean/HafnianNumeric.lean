import HafnianPivots
import HafnianInterpolate
import PermanentProgramPoly
namespace HafnianMod.Numeric
open Finset Matrix PermanentMod.Host Groundwork Groundwork.Prog
def modSize (N k : ℕ) := denom N k * 2^k
theorem mod_pos (N k : ℕ) : 0<modSize N k :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (PermanentMod.Scalar.scale_pos _ _) _)) (by positivity)
theorem nil (N k i : ℕ) : modSize N k ∣ (PermanentMod.Scalar.scale (N/2) k*i)^PermanentMod.Scalar.rounds (N/2) k := by
  apply dvd_trans _ (PermanentMod.Scalar.nil_modulus ..)
  refine ⟨(2*k).factorial,?_⟩
  unfold modSize denom PermanentMod.Scalar.modulus PermanentMod.Scalar.divisor
  ring
def rev (n i : ℕ) := n-1-i
def sym (n m : ℕ) (l : List ℕ) (cut i j : ℕ) :=
  if i < j then (if i*n+j < cut then atCell n l i j else 0)
  else if j < i then sub m 0 (if j*n+i < cut then atCell n l j i else 0) else 0
def standardList (n m : ℕ) (l : List ℕ) (cut : ℕ) := matrix n fun i j =>
  let e := sym n m l cut (rev n i) j
  if i < rev n i then sub m 0 e else e
def inverseList (n m z h : ℕ) (l : List ℕ) (cut : ℕ) := PermanentMod.Host.inverse n m z n h (standardList n m l cut)
def uEntry (n m z h : ℕ) (l : List ℕ) (cut i j : ℕ) :=
  let a := atCell n (inverseList n m z h l cut) i (rev n j)
  cap m (if j < rev n j then a else sub m 0 a)
def bEntry (n m z : ℕ) (l : List ℕ) (i j : ℕ) :=
  cap m ((if j=rev n i then 1 else 0)+z*atCell n l i j)
def pivotEntry (n m z h : ℕ) (l : List ℕ) (t : ℕ) :=
  let i := t/n
  let j := t%n
  if i < j then sub m 1 (z*atCell n l i j*uEntry n m z h l t i j) else 1
def scalar (n m z h : ℕ) (l : List ℕ) := cap m (prodUp (n*n) (pivotEntry n m z h l))

variable {n m : ℕ}
theorem rev_eq (i : Fin n) : rev n i=i.rev.val := by simp [rev,Fin.val_rev]; omega
theorem sym_ok (hm : 0<m) (l : List ℕ) (cut : ℕ) (i j : Fin n) :
    (sym n m l cut i j : ZMod m)=skew (slice (readMat n m l) cut) i j := by
  unfold sym skew slice ptr
  have hsub (a : ℕ) : (sub m 0 a : ZMod m) = -(a:ZMod m) := by simp [cast_sub hm]
  by_cases a : i.val < j.val <;> by_cases b : j.val < i.val <;>
    by_cases c : i.val*n+j.val < cut <;> by_cases d : j.val*n+i.val < cut <;>
      simp [a,b,c,d,hsub,Fin.lt_def,readMat]
theorem standard_ok (even : Even n) (hm : 0<m) (l : List ℕ) (cut : ℕ) :
    readMat n m (standardList n m l cut)=standard (slice (readMat n m l) cut) := by
  ext i j
  simp only [readMat,standardList,Matrix.of_apply,matrix_at,standard,Matrix.neg_apply,Matrix.mul_apply,
    base_entry even,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [rev_eq]
  have eq := sym_ok hm l cut i.rev j
  by_cases h : i.val < i.rev.val <;> simp only [h,direction,Fin.lt_def,if_true,if_false,cast_sub hm,Nat.cast_zero,zero_sub,one_mul,neg_one_mul,neg_neg,eq] <;> rfl
theorem inverse_ok (even : Even n) (hm : 0<m) (l : List ℕ) (cut z h : ℕ) :
    readMat n m (inverseList n m z h l cut)=
      PermanentMod.Border.neumann (standard (slice (readMat n m l) cut)) (z:ZMod m) h := by
  rw [inverseList,PermanentMod.Host.inverse_ok _ _ _ _ _ hm,standard_ok even hm]
  congr 1
  ext i j
  simp [PermanentMod.Border.prefixRows]
theorem u_ok (even : Even n) (hm : 0<m) (l : List ℕ) (cut z h : ℕ) (i j : Fin n) :
    (uEntry n m z h l cut i j : ZMod m)=inverse (slice (readMat n m l) cut) (z:ZMod m) h i j := by
  have hbase (a : Fin n) : (j=a.rev) ↔ a=j.rev := by constructor <;> rintro h <;> simp [h]
  unfold uEntry inverse
  rw [cast_cap hm,rev_eq]
  simp only [Matrix.mul_apply,Matrix.neg_apply,base_entry even,hbase,neg_ite,neg_zero,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,if_true,dir_rev even,neg_neg]
  have eq := congrArg (fun B : Matrix (Fin n) (Fin n) (ZMod m) => B i j.rev) (inverse_ok even hm l cut z h)
  change (atCell n (inverseList n m z h l cut) i j.rev : ZMod m)=_ at eq
  by_cases ht : j.val < j.rev.val <;> simp only [direction,Fin.lt_def,ht,if_true,if_false,cast_sub hm,Nat.cast_zero,zero_sub,eq,mul_one,mul_neg_one]
theorem b_ok (hm : 0<m) (l : List ℕ) (z : ℕ) (i j : Fin n) :
    (bEntry n m z l i j : ZMod m)=shifted (readMat n m l) (z:ZMod m) i j := by
  unfold bEntry
  rw [cast_cap hm,rev_eq]
  change _ = (if j=i.rev then 1 else 0) + (z:ZMod m)*(atCell n l i j:ZMod m)
  by_cases he : j=i.rev
  · rw [if_pos he,if_pos (congrArg Fin.val he)]; push_cast; rfl
  · rw [if_neg he,if_neg (fun h => he (Fin.ext h))]; push_cast; rfl
theorem scalar_ok (even : Even n) (hm : 0<m) (l : List ℕ) (z h : ℕ) (hz : (z:ZMod m)^h=0) :
    (scalar n m z h l : ZMod m)=pfOn (shifted (readMat n m l) (z:ZMod m)) univ := by
  rw [pf_pivots even _ hz,scalar,cast_cap hm,prod_fin,Nat.cast_prod]
  apply prod_congr rfl
  intro t _
  let e : Edge n := finProdFinEquiv.symm t
  have a : t.val/n=e.1.val := rfl
  have b : t.val%n=e.2.val := rfl
  simp only [pivotEntry,piv,a,b]
  change ((if e.1.val < e.2.val then _ else _ : ℕ) : ZMod m) = if e.1 < e.2 then _ else _
  by_cases he : e.1 < e.2
  · simp only [if_pos he,if_pos (show e.1.val < e.2.val from he),cast_sub hm,Nat.cast_one,
      Nat.cast_mul,u_ok even hm l _ _ _ e.1 e.2]
    rfl
  · simp only [if_neg he,if_neg (show ¬e.1.val < e.2.val from he),Nat.cast_one]
end HafnianMod.Numeric
