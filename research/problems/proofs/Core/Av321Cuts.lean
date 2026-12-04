import Core.Av321FlowSum
import Core.Av321PathSum
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
abbrev timeCount := (program A).length
abbrev width (n : ℕ) := n*n
abbrev stride (n : ℕ) := n*n+1

lemma block_lt {t T i w : ℕ} (ht : t<T) (hi : i<w+1) :
    t*(w+1)+i<T*(w+1) := by
  have mult := Nat.mul_le_mul_right (w+1) ht
  rw [Nat.succ_mul] at mult; omega

def ri (t : Fin (timeCount A)) (i : Fin (width n)) : Index A :=
  ⟨(holes n).length+t.val*(stride n)+(1+i.val),by
    have h := block_lt t.isLt (show 1+i.val<n*n+1 by have := i.isLt; unfold width at this; omega)
    change _<(holes n).length+ (program A).length*(stride n)
    unfold timeCount stride at *; omega⟩

def ci (t : Fin (timeCount A)) (i : Fin (width n)) : Index A :=
  ⟨t.val*(stride n)+i.val,by
    have h := block_lt t.isLt (show i.val<n*n+1 by have := i.isLt; unfold width at this; omega)
    change _<(holes n).length+(program A).length*(stride n)
    unfold timeCount stride at *; omega⟩

theorem rk_ri (t : Fin (timeCount A)) (i : Fin (width n)) :
    rk A (ri A t i) = (t.val+1)*(stride n)+i.val := by
  change rowKey (n*n) (holes n) ((holes n).length+t.val*stride n+(1+i.val)) = _
  unfold rowKey; split_ifs with h
  · omega
  · rw [Nat.succ_mul]; change _ = t.val*(n*n+1)+(n*n+1)+i.val; unfold stride; omega

theorem ck_ci (t : Fin (timeCount A)) (i : Fin (width n)) :
    ck A (ci A t i) = t.val*stride n+i.val := by
  have h := block_lt t.isLt (Nat.lt_succ_of_lt i.isLt)
  simp [ck,ci,colKey,h,stride,width,timeCount] at *

theorem key_time {w t i : ℕ} (hi : i<w+1) :
    (t*(w+1)+i)/(w+1)=t ∧ (t*(w+1)+i)%(w+1)=i := by
  rw [Nat.mul_comm t (w+1),Nat.mul_add_div (by omega),Nat.mul_add_mod]
  simp [Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem cell_entry (t : Fin (timeCount A)) (i j : Fin (width n)) :
    board A (ri A t i) (ci A t j) = (program A)[t.val].entry i.val j.val := by
  change keyedEntry _ _ (rk A _) (ck A _) = _
  rw [rk_ri,ck_ci]
  have hr := key_time (t:=t.val+1) (Nat.lt_succ_of_lt i.isLt)
  have hc := key_time (t:=t.val) (Nat.lt_succ_of_lt j.isLt)
  have ne : (t.val+1)*stride n+i.val≠t.val*stride n+j.val := by
    rw [Nat.succ_mul]; have := j.isLt; unfold width stride at *; omega
  simp [keyedEntry,ne,hr,hc,stride,width,i.isLt,j.isLt] at *

def ins (F : Flow A) (t : Fin (timeCount A)) : Mask :=
  (univ.filter (fun i : Fin (width n) => ci A t i ∈ F.cols)).image Fin.val
def outs (F : Flow A) (t : Fin (timeCount A)) : Mask :=
  (univ.filter (fun i : Fin (width n) => ri A t i ∈ F.rows)).image Fin.val

lemma ins_mem (F : Flow A) (t : Fin (timeCount A)) {i : ℕ} :
    i ∈ ins A F t ↔ ∃ h : i<width n, ci A t ⟨i,h⟩∈F.cols := by
  simp only [ins,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨v,h⟩,hm,rfl⟩; exact ⟨h,hm⟩
  · rintro ⟨h,hm⟩; exact ⟨⟨i,h⟩,hm,rfl⟩

lemma outs_mem (F : Flow A) (t : Fin (timeCount A)) {i : ℕ} :
    i ∈ outs A F t ↔ ∃ h : i<width n, ri A t ⟨i,h⟩∈F.rows := by
  simp only [outs,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨v,h⟩,hm,rfl⟩; exact ⟨h,hm⟩
  · rintro ⟨h,hm⟩; exact ⟨⟨i,h⟩,hm,rfl⟩

lemma common_active (F : Flow A) (r c : Index A) (eq : rk A r = ck A c) :
    r∈F.rows ↔ c∈F.cols := by
  apply not_iff_not.mp
  have images : ∀ x, x∈F.rowsᶜ.image (rk A) ↔ x∈F.colsᶜ.image (ck A) := by rw [F.wireBalance]; simp
  specialize images (rk A r)
  conv_rhs at images => rw [eq]
  simpa [(rk_mono A).injective.eq_iff,(ck_mono A).injective.eq_iff] using images

theorem cut_conservation (F : Flow A) (t u : Fin (timeCount A)) (h : t.val+1=u.val) :
    outs A F t = ins A F u := by
  ext i; rw [ins_mem,outs_mem]
  apply exists_congr; intro hi
  apply common_active
  simp [rk_ri,ck_ci,h]

lemma row_decode (F : Flow A) (r : F.rows) :
    ∃ (t : Fin (timeCount A)) (i j : Fin (width n)),
      r.val=ri A t i ∧ (F.matching r).val=ci A t j := by
  let x := rk A r.val
  let y := ck A (F.matching r).val
  let b := stride n
  have h := local_shape (F.allowed r) (F.localKeys r)
  change x/b=y/b+1 ∧ x%b<width n ∧ y%b<width n at h
  have dx := Nat.div_add_mod' x b
  have dy := Nat.div_add_mod' y b
  rw [h.1] at dx
  have top := rk_bound A r.val
  change x<timeCount A*b+width n at top
  have ht : y/b<timeCount A := by
    by_contra no
    have m := Nat.mul_le_mul_right b (Nat.le_of_not_gt no)
    rw [Nat.succ_mul] at dx
    have : width n < b := Nat.lt_succ_self _
    omega
  refine ⟨⟨_,ht⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩,(rk_mono A).injective ?_,(ck_mono A).injective ?_⟩
  · rw [rk_ri]; exact dx.symm
  · rw [ck_ci]; exact dy.symm

lemma ri_inj {t u : Fin (timeCount A)} {i j : Fin (width n)} (h : ri A t i=ri A u j) :
    t=u ∧ i=j := by
  have eq := congrArg (rk A) h
  rw [rk_ri,rk_ri] at eq
  have p := congrArg (· / stride n) eq; have q := congrArg (· % stride n) eq
  have hi := key_time (t:=t.val+1) (Nat.lt_succ_of_lt i.isLt)
  have hj := key_time (t:=u.val+1) (Nat.lt_succ_of_lt j.isLt)
  exact ⟨Fin.ext (Nat.succ.inj (hi.1.symm.trans (p.trans hj.1))), Fin.ext (hi.2.symm.trans (q.trans hj.2))⟩

lemma ci_inj {t u : Fin (timeCount A)} {i j : Fin (width n)} (h : ci A t i=ci A u j) :
    t=u ∧ i=j := by
  have eq := congrArg (ck A) h
  rw [ck_ci,ck_ci] at eq
  have p := congrArg (· / stride n) eq; have q := congrArg (· % stride n) eq
  have hi := key_time (t:=t.val) (Nat.lt_succ_of_lt i.isLt)
  have hj := key_time (t:=u.val) (Nat.lt_succ_of_lt j.isLt)
  exact ⟨Fin.ext (hi.1.symm.trans (p.trans hj.1)),Fin.ext (hi.2.symm.trans (q.trans hj.2))⟩
end
end Av321Compiler
