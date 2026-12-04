import PermanentHostArithmetic

namespace PermanentMod.Host
open Groundwork Groundwork.Prog Finset Matrix
variable {α : Type} [Enc α]

def sumUp (n : ℕ) (f : ℕ→ℕ) := total ((List.range n).map f)
def prodUp (n : ℕ) (f : ℕ→ℕ) := product ((List.range n).map f)

theorem sum_fin (n : ℕ) (f : ℕ→ℕ) : sumUp n f= ∑ i : Fin n, f i := by
  simp [sumUp,WeightedCSP.Prepare.map_range,List.sum_ofFn]
theorem prod_fin (n : ℕ) (f : ℕ→ℕ) : prodUp n f= ∏ i : Fin n, f i := by
  simp [prodUp,WeightedCSP.Prepare.map_range,List.prod_ofFn]
theorem sum_poly {n : α→ℕ} {f : α→ℕ→ℕ} (hn : Unary n) (hf : PolyT fun p : α×ℕ => f p.1 p.2) :
    PolyT fun x => sumUp (n x) (f x) := total_poly (PolyT.map hf (PolyT.range hn))
theorem prod_poly {n : α→ℕ} {f : α→ℕ→ℕ} (hn : Unary n) (hf : PolyT fun p : α×ℕ => f p.1 p.2) :
    PolyT fun x => prodUp (n x) (f x) := product_poly (PolyT.map hf (PolyT.range hn))

def dot (n : ℕ) (A X : List ℕ) (i j : ℕ) := sumUp n fun l => atCell n A i l * atCell n X l j
theorem dot_poly {n i j : α→ℕ} {A X : α→List ℕ} (hn : Unary n) (hi : PolyT i) (hj : PolyT j)
    (hA : PolyT A) (hX : PolyT X) : PolyT fun x => dot (n x) (A x) (X x) (i x) (j x) := by
  have := hn.poly
  apply sum_poly hn
  fun_prop

def sub (m x y : ℕ) := cap m (x+m-cap m y)
@[fun_prop] theorem sub_poly {m x y : α→ℕ} (hm : PolyT m) (hx : PolyT x) (hy : PolyT y) :
    PolyT fun i => sub (m i) (x i) (y i) := by unfold sub; fun_prop

theorem cast_sub {m : ℕ} (hm : 0<m) (x y : ℕ) : (sub m x y : ZMod m) = x-y := by
  unfold sub
  rw [cast_cap hm,Nat.cast_sub (by have := cap_le m y; omega),Nat.cast_add,ZMod.natCast_self,add_zero,cast_cap hm]

def next (n m z r : ℕ) (A X : List ℕ) := matrix n fun i j =>
  sub m (if i=j then 1 else 0) (if i<r then z * dot n A X i j else 0)

def inverse (n m z r h : ℕ) (A : List ℕ) :=
  (List.range h).foldl (fun X _ => next n m z r A X) (matrix n fun _ _ => 0)

def readMat (n m : ℕ) (A : List ℕ) : Square n (ZMod m) := of fun i j => atCell n A i j

theorem dot_ok (n m : ℕ) (A X : List ℕ) (i j : Fin n) :
    (dot n A X i j : ZMod m) = (readMat n m A * readMat n m X) i j := by
  simp [dot,sum_fin,Matrix.mul_apply,readMat]

theorem next_ok (n m z r : ℕ) (hm : 0<m) (A X : List ℕ) :
    readMat n m (next n m z r A X) =
    1 - (z:ZMod m) • Border.prefixRows (readMat n m A) r * readMat n m X := by
  ext i j
  change ((atCell n (matrix n _) i j : ℕ) : ZMod m)=_
  rw [matrix_at,cast_sub hm]
  have diag : ((if i.val=j.val then 1 else 0 : ℕ) : ZMod m)=(1 : Square n (ZMod m)) i j := by
    by_cases h : i=j
    · subst j; simp
    · simp [h,Fin.val_ne_of_ne h]
  rw [diag]
  by_cases e : i.val<r <;> simp [e,Border.prefixRows,Matrix.mul_apply,dot,sum_fin,readMat,mul_sum,mul_assoc]

theorem inverse_ok (n m z r h : ℕ) (hm : 0<m) (A : List ℕ) :
    readMat n m (inverse n m z r h A)=Border.neumann (Border.prefixRows (readMat n m A) r) (z:ZMod m) h := by
  induction h with
  | zero =>
    ext i j
    simp [inverse,readMat,matrix_at,Border.neumann]
  | succ h ih =>
    simp only [inverse,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [next_ok _ _ _ _ hm,← show _ = (List.range h).foldl _ _ from (rfl : inverse n m z r h A = _),ih,Border.horner]

theorem next_poly {n m z r : α→ℕ} {A X : α→List ℕ} (hn : Unary n)
    (hm : PolyT m) (hz : PolyT z) (hr : PolyT r) (hA : PolyT A) (hX : PolyT X) :
    PolyT fun x => next (n x) (m x) (z x) (r x) (A x) (X x) := by
  apply matrix_poly hn
  have dotp := dot_poly (hn.comp (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.1))
    (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.2.1) (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.2.2)
    (hA.comp (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.1)) (hX.comp (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.1))
  fun_prop

theorem inverse_poly {n m z r h : α→ℕ} {A : α→List ℕ} (hn : Unary n)
    (hm : PolyT m) (hz : PolyT z) (hr : PolyT r) (hh : Unary h) (hA : PolyT A) :
    PolyT fun x => inverse (n x) (m x) (z x) (r x) (h x) (A x) := by
  have repl : PolyT fun x => List.replicate (n x*n x) (m x) := by
    simpa using PolyT.map (f:=fun (x : α) (_ : ℕ) => m x) (by fun_prop) (PolyT.range (hn.mul hn))
  apply boundedFold (bound:=fun x => List.replicate (n x*n x) (m x)) (PolyT.range hh)
    (matrix_poly hn (PolyT.const 0)) repl
  · let fst (p : α×List ℕ×ℕ) := p.1
    have hf : PolyT fst := by unfold fst; fun_prop
    exact next_poly (hn.comp hf) (hm.comp hf) (hz.comp hf) (hr.comp hf) (hA.comp hf) (by fun_prop)
  · intro x l i
    let L := next (n x) (m x) (z x) (r x) (A x) l
    have b : ∀ t∈L,t≤m x := by
      intro t ht
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      exact cap_le _ _
    simpa only [L,next,matrix_len] using len_cap_list (m x) L b

def pivotVal (n m z h : ℕ) (A : List ℕ) (i : ℕ) :=
  cap m (1+z*dot n A (inverse n m z i h A) i i)
def detVal (n m z h : ℕ) (A : List ℕ) :=
  cap m (prodUp n fun i => pivotVal n m z h A i)

theorem det_ok (n m z h : ℕ) (hm : 0<m) (hz : (z:ZMod m)^h=0) (A : List ℕ) :
    (detVal n m z h A : ZMod m)=(1+(z:ZMod m) • readMat n m A).det := by
  rw [Border.determinant _ _ hz]
  simp only [detVal,cast_cap hm,prod_fin,Nat.cast_prod]
  apply prod_congr rfl; intro i _
  rw [pivotVal,cast_cap hm,Nat.cast_add,Nat.cast_one,Nat.cast_mul,dot_ok,inverse_ok _ _ _ _ _ hm]
  simp [Border.pivot,Matrix.mul_apply,mul_sum,mul_assoc]

theorem det_poly {n m z h : α→ℕ} {A : α→List ℕ} (hn : Unary n)
    (hm : PolyT m) (hz : PolyT z) (hh : Unary h) (hA : PolyT A) :
    PolyT fun x => detVal (n x) (m x) (z x) (h x) (A x) := by
  unfold detVal
  apply cap_poly hm (prod_poly hn ?_)
  let fst (p : α×ℕ) := p.1
  have hf : PolyT fst := by unfold fst; fun_prop
  have id : PolyT fun p : α×ℕ => p.2 := by fun_prop
  have inv := inverse_poly (hn.comp hf) (hm.comp hf) (hz.comp hf) id (hh.comp hf) (hA.comp hf)
  have dd := dot_poly (hn.comp hf) id id (hA.comp hf) inv
  unfold pivotVal; fun_prop

end PermanentMod.Host
