import Serial

namespace WeightedCSP

open Groundwork Groundwork.Prog Input Serial

namespace Instance
variable {v n : ℕ} (I : Instance v n)

/-- Change only definitional dimensions, leaving the ordered labels intact. -/
def reindex {v' n' : ℕ} (hv : v'=v) (hn : n'=n) : Instance v' n' where
  adjacent a b := I.adjacent (Fin.cast hv a) (Fin.cast hv b)
  symm _ _ := I.symm _ _
  unary a u := I.unary (Fin.cast hv a) (Fin.cast hn u)
  table a b u t := I.table (Fin.cast hv a) (Fin.cast hv b) (Fin.cast hn u) (Fin.cast hn t)

theorem reindex_value {v' n' : ℕ} (hv : v'=v) (hn : n'=n) :
    (I.reindex hv hn).value = I.value := by subst v'; subst n'; rfl

theorem reindex_degree {v' n' d : ℕ} (hv : v'=v) (hn : n'=n) :
    (I.reindex hv hn).DegreeLE d ↔ I.DegreeLE d := by subst v'; subst n'; rfl

theorem ext_data {J : Instance v n} (ha : I.adjacent=J.adjacent) (hu : I.unary=J.unary)
    (ht : I.table=J.table) : I=J := by cases I; cases J; congr

end Instance

namespace Encode
variable {v n : ℕ}

def pair {r s : ℕ} (a : Fin r) (b : Fin s) := finProdFinEquiv (a,b)
theorem pair_pos {r s : ℕ} (a : Fin r) (b : Fin s) : (pair a b).val = a.val*s+b.val := by
  simp only [pair, finProdFinEquiv_apply_val]; ring
def paired {α : Type} {r s : ℕ} (f : Fin r → Fin s → α) (i : Fin (r*s)) :=
  f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
@[simp] theorem paired_pair {α : Type} {r s : ℕ} (f : Fin r → Fin s → α) (a : Fin r) (b : Fin s) :
    paired f (pair a b) = f a b := by simp [paired,pair]

def graph (I : Instance v n) (j : Fin (v^2)) := paired I.adjacent (Fin.cast (by ring) j)
def unaryRow (I : Instance v n) := paired I.unary
def binaryRow (I : Instance v n) :=
  paired (fun i t => paired (fun j u => paired (fun a b => I.table a b u t) j) i)
def records (I : Instance v n) := List.ofFn (unaryRow I) ++ List.ofFn (binaryRow I)
def word (I : Instance v n) (w : ℕ) := wrap v n (w+1) (graph I) (records I)

@[simp] theorem length_records (I : Instance v n) : (records I).length = v*n+v*v*n*n := by simp [records]

theorem un_at (I : Instance v n) (a : Fin v) (u : Fin n) :
    (records I)[(pair a u).val]'(by simp only [length_records]; have := (pair a u).isLt; omega) =
      I.unary a u := by simp [records,List.getElem_append_left,unaryRow]

theorem bin_at (I : Instance v n) (a b : Fin v) (u t : Fin n) :
    let i := pair (pair (pair a b) u) t
    (records I)[v*n+i.val]'(by simp only [length_records]; have := i.isLt; omega) = I.table a b u t := by
  intro i
  simp [records,List.getElem_append_right,binaryRow,i]

theorem magnitude {z : ℤ} {w : ℕ} (h : |z|≤(2:ℤ)^w) : z.natAbs<2^(w+1) := by
  have h' : (z.natAbs:ℤ)≤(2:ℤ)^w := by simpa [Int.natCast_natAbs] using h
  have h'' : z.natAbs≤2^w := by exact_mod_cast h'
  rw [pow_succ]; have := Nat.one_le_pow w 2 (by decide); omega

theorem graph_read (I : Instance v n) (w : ℕ) (a b : Fin v) :
    edge (word I w) a b = I.adjacent a b := by
  let lo := min a b
  let hi := max a b
  have pos : min a.val b.val*v+max a.val b.val = (pair lo hi).val := (pair_pos lo hi).symm
  have idx : min a.val b.val*v+max a.val b.val < v^2 := by rw [pos,pow_two]; exact (pair lo hi).isLt
  rw [word,at_edge _ _ _ _ _ _ _ idx]
  unfold graph
  have key : Fin.cast (show v^2=v*v by ring) ⟨_,idx⟩ = pair lo hi := Fin.ext pos
  rw [key,paired_pair]
  rcases le_total a b with h|h
  · simp [lo,hi,min_eq_left h,max_eq_right h]
  · simpa [lo,hi,min_eq_right h,max_eq_left h] using I.symm b a

theorem unary_read (I : Instance v n) {w : ℕ} (hw : I.BitsLE w) (a : Fin v) (u : Fin n) :
    unaryWeight (word I w) a u = I.unary a u := by
  simp only [unaryWeight,word,n_wrap,← pair_pos]
  have hi : (pair a u).val < (records I).length := by rw [length_records]; have := (pair a u).isLt; omega
  rw [signed_at _ _ _ _ _ hi,un_at]
  rw [un_at]; exact magnitude (hw.1 _ _)

theorem binary_read (I : Instance v n) {w : ℕ} (hw : I.BitsLE w) (a b : Fin v) (u t : Fin n) :
    pairWeight (word I w) a b u t = I.table a b u t := by
  simp only [pairWeight,word,v_wrap,n_wrap,←pair_pos]
  let i := pair (pair (pair a b) u) t
  have hi : v*n+i.val < (records I).length := by rw [length_records]; exact Nat.add_lt_add_left i.isLt _
  rw [signed_at _ _ _ _ _ hi,bin_at]
  rw [bin_at]; exact magnitude (hw.2 _ _ _ _)

theorem model_word (I : Instance v n) {w : ℕ} (hw : I.BitsLE w) :
    model (word I w) = I.reindex (by simp [word]) (by simp [word]) := by
  apply Instance.ext_data
  · funext a b; exact graph_read I w (Fin.cast (v_wrap ..) a) (Fin.cast (v_wrap ..) b)
  · funext a u; exact unary_read I hw (Fin.cast (v_wrap ..) a) (Fin.cast (n_wrap ..) u)
  · funext a b u t
    exact binary_read I hw (Fin.cast (v_wrap ..) a) (Fin.cast (v_wrap ..) b) (Fin.cast (n_wrap ..) u) (Fin.cast (n_wrap ..) t)

@[simp] theorem word_length (I : Instance v n) (w : ℕ) :
    (word I w).length = v+n+(w+1)+3+v^2+(v*n+v*v*n*n)*(w+2) := by
  simp [word,wrap_length]

end Encode
end WeightedCSP
