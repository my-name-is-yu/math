import PermanentBorder
import ToTuring.Lib.Nat2

namespace PermanentMod.Host
open Groundwork Groundwork.Prog
variable {α β ε : Type} [Enc α] [Enc β] [Enc ε]

theorem boundedFold {l : α→List ε} {start bound : α→β} {step : α→β→ε→β}
    (hl : PolyT l) (hs : PolyT start) (hb : PolyT bound)
    (hp : PolyT fun p : α×β×ε => step p.1 p.2.1 p.2.2)
    (hle : ∀ x s e,len (step x s e)≤len (bound x)) :
    PolyT fun x => (l x).foldl (step x) (start x) := by
  obtain ⟨_,b,pb,_,_,hsize⟩ := hb.elim
  exact PolyT.foldl_add hl hs hp ⟨b,pb,fun x s e _ => (hle x s e).trans
    ((hsize x).trans (Nat.le_add_left _ _))⟩

def product (l : List ℕ) := l.foldl (·*·) 1
@[simp] theorem product_eq (l : List ℕ) : product l=l.prod := by
  exact List.prod_eq_foldl_nat.symm
@[fun_prop] theorem product_poly {l : α→List ℕ} (hl : PolyT l) : PolyT fun x => product (l x) := by
  obtain ⟨_,b,pb,_,_,hsize⟩ := hl.elim
  unfold product
  apply PolyT.foldl_add (g:=fun _ s e => s*e) hl (PolyT.const 1) (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.2.1*p.2.2)
  exact ⟨b,pb,fun x s e he => (PolyT.len_mul_le s e).trans (Nat.add_le_add_left
    ((len_le_of_mem he).trans (hsize x)) _)⟩

def total (l : List ℕ) := l.foldl (·+·) 0
@[simp] theorem total_eq (l : List ℕ) : total l=l.sum := List.sum_eq_foldl_nat.symm
@[fun_prop] theorem total_poly {l : α→List ℕ} (hl : PolyT l) : PolyT fun x => total (l x) := by
  obtain ⟨_,b,pb,_,_,hsize⟩ := hl.elim
  unfold total
  apply PolyT.foldl_add (g:=fun _ s e => s+e) hl (PolyT.const 0) (by fun_prop : PolyT fun p : α×ℕ×ℕ => p.2.1+p.2.2)
  refine ⟨fun n => b n+4,pb.add (PB.const 4),?_⟩
  intro x s e he
  have h := (len_nat_mono (show s+e≤s+s+e by omega)).trans (PolyT.len_dbl_add_le s e)
  have hh := (len_le_of_mem he).trans (hsize x); dsimp only; omega

def fact (n : ℕ) := product ((List.range n).map (·+1))
theorem fact_ok (n : ℕ) : fact n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [fact,List.range_succ,Nat.factorial_succ,mul_comm] using congrArg (·*(n+1)) ih
theorem fact_poly {n : α→ℕ} (hn : Unary n) : PolyT fun x => fact (n x) := by
  unfold fact
  have := PolyT.range hn
  fun_prop

def cap (m x : ℕ) := x%(max 1 m)
@[fun_prop] theorem cap_poly {m x : α→ℕ} (hm : PolyT m) (hx : PolyT x) :
    PolyT fun i => cap (m i) (x i) := by unfold cap; fun_prop
theorem cap_le (m x : ℕ) : cap m x≤m := by
  unfold cap
  have h := Nat.mod_lt x (by omega : 0<max 1 m); omega
theorem cast_cap {m : ℕ} (hm : 0<m) (x : ℕ) : (cap m x : ZMod m) = x := by
  simp [cap,max_eq_right (by omega : 1≤m)]

def tab (n : ℕ) (f : ℕ→ℕ) := (List.range (n*n)).map fun j => f j
def atCell (n : ℕ) (xs : List ℕ) (i j : ℕ) := xs.getD (i*n+j) 0
@[fun_prop] theorem at_poly {n i j : α→ℕ} {xs : α→List ℕ} (hn : PolyT n) (hi : PolyT i)
    (hj : PolyT j) (hx : PolyT xs) : PolyT fun x => atCell (n x) (xs x) (i x) (j x) := by
  unfold atCell; fun_prop

def matrix (n : ℕ) (f : ℕ→ℕ→ℕ) := tab n fun p => f (p/n) (p%n)
@[simp] theorem matrix_len (n : ℕ) (f) : (matrix n f).length=n*n := by simp [matrix,tab]
theorem matrix_at (n : ℕ) (f) (i j : Fin n) : atCell n (matrix n f) i j=f i j := by
  have p := WeightedCSP.Encode.pair_pos i j
  have h : i.val*n+j.val<n*n := p ▸ (WeightedCSP.Encode.pair i j).isLt
  have pos := Nat.zero_lt_of_lt j.isLt
  have div : (i.val*n+j.val)/n=i.val := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt j.isLt,zero_add]
  simp [matrix,tab,atCell,List.getD_eq_getElem?_getD,h,div,Nat.mod_eq_of_lt j.isLt]

theorem matrix_poly {n : α→ℕ} {f : α→ℕ→ℕ→ℕ} (hn : Unary n)
    (hf : PolyT fun p : α×ℕ×ℕ => f p.1 p.2.1 p.2.2) :
    PolyT fun x => matrix (n x) (f x) := by
  have := PolyT.range (hn.mul hn)
  have := hn.poly
  unfold matrix tab
  apply PolyT.map _ (by assumption)
  exact PolyT.comp (g:=fun p : α×ℕ => (p.1,p.2/n p.1,p.2%n p.1)) hf (by fun_prop)

theorem len_cap_list (m : ℕ) (l : List ℕ) (h : ∀ x∈l,x≤m) :
    len l≤len (List.replicate l.length m) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := len_nat_mono (h x (by simp))
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp [len_list,List.replicate_succ] at tail ⊢; omega

end PermanentMod.Host
