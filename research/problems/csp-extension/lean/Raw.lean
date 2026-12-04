import Factors
import Reader

namespace WeightedCSP.Raw

open Groundwork Groundwork.Prog Serial Input Factors Encode

def record {v n : ℕ} (f : Factor v n) : List ℤ :=
  (f.lo.val:ℤ) :: (f.hi.val:ℤ) :: List.ofFn (paired f.weight)
@[simp] theorem record_length {v n : ℕ} (f : Factor v n) :
    (record f).length = n*n+2 := by simp [record]
def rows {v n m : ℕ} (F : Tables v n m) := (List.ofFn F).flatMap record
def width (v w : ℕ) := v+w+1
/-- m followed by v,n,s, v² reserved zero bits, then m consecutive factors.
Each factor is two endpoints and an n-by-n signed table. -/
def encode {v n m : ℕ} (F : Tables v n m) (w : ℕ) :=
  header m (wrap v n (width v w) (fun _ => false) (rows F))

def entry (x : Word) (j k : ℕ) : ℤ :=
  let y := tail x
  signed y (j*((domain y)*(domain y)+2)+k)
def left  (x : Word) (j : ℕ) := (entry x j 0).natAbs
def right (x : Word) (j : ℕ) := (entry x j 1).natAbs
def weight (x : Word) (j u t : ℕ) := entry x j (2+u*domain (tail x)+t)

theorem drops {α β : Type} (l : List α) (f : α→List β) (r : ℕ) (hl : ∀ a,(f a).length=r)
    {j : ℕ} (hj : j<l.length) :
    ∃ rest, (l.flatMap f).drop (j*r) = f l[j] ++ rest := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => exact ⟨l.flatMap f,by simp⟩
    | succ j =>
      obtain ⟨rest,h⟩ := ih (j:=j) (by simpa using hj)
      refine ⟨rest,?_⟩
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [Nat.succ_mul,Nat.add_comm,←hl a,List.drop_length_add_append,hl,h]

theorem flat_length {α β : Type} (l : List α) (f : α→List β) {r : ℕ} (h : ∀ a,(f a).length=r) :
    (l.flatMap f).length=l.length*r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

variable {v n m : ℕ} (F : Tables v n m)
@[simp] theorem rows_length : (rows F).length=m*(n*n+2) := by
  simp [rows,flat_length _ _ record_length]

theorem rows_get (j : Fin m) (k : ℕ) (hk : k<n*n+2) :
    ∃ hi : j.val*(n*n+2)+k < (rows F).length,
      (rows F)[j.val*(n*n+2)+k] = (record (F j))[k]'(by simpa using hk) := by
  have hi : j.val*(n*n+2)+k < (rows F).length := by
    rw [rows_length]
    have := Nat.mul_le_mul_right (n*n+2) j.isLt
    rw [Nat.succ_mul] at this
    omega
  refine ⟨hi,?_⟩
  obtain ⟨r,h⟩ := drops (List.ofFn F) record _ record_length (j:=j.val) (by simp)
  change (rows F).drop _ = _ at h
  simp only [List.getElem_ofFn] at h
  have eq := congrArg (fun l : List ℤ => l[k]?) h
  simp only [List.getElem?_drop,List.getElem?_append_left (by simpa using hk : k<(record (F j)).length),
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by simpa using hk : k<(record (F j)).length)] at eq
  exact Option.some.inj eq

theorem entry_read {w : ℕ} (j : Fin m) (k : ℕ) (hk : k<n*n+2)
    (hb : ((record (F j))[k]'(by simpa using hk)).natAbs<2^(width v w)) :
    entry (encode F w) j k = (record (F j))[k]'(by simpa using hk) := by
  obtain ⟨hi,eq⟩ := rows_get F j k hk
  simp only [entry,encode,tail_prefix,n_wrap]
  rw [signed_at _ _ _ _ _ hi,eq]
  rwa [eq]

theorem endpoint_fits (w : ℕ) (a : Fin v) : a.val < 2^(width v w) :=
  a.isLt.trans_le ((Nat.lt_two_pow_self (n:=v)).le.trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega)))

theorem left_read (w : ℕ) (j : Fin m) : left (encode F w) j = (F j).lo.val := by
  unfold left
  rw [entry_read F j 0 (by omega)]
  · simp [record]
  · simpa [record] using endpoint_fits w (F j).lo
theorem right_read (w : ℕ) (j : Fin m) : right (encode F w) j = (F j).hi.val := by
  unfold right
  rw [entry_read F j 1 (by omega)]
  · simp [record]
  · simpa [record] using endpoint_fits w (F j).hi
theorem weight_read {w : ℕ} (hw : BitsLE F w) (j : Fin m) (u t : Fin n) :
    weight (encode F w) j u t = (F j).weight u t := by
  unfold weight
  have dn : domain (tail (encode F w))=n := by simp [encode]
  rw [dn, Nat.add_assoc,←pair_pos]
  have hk : 2+(pair u t).val < n*n+2 := by have := (pair u t).isLt; omega
  have atPos : (record (F j))[2+(pair u t).val]'(by simpa using hk) = (F j).weight u t := by
    simpa only [Nat.add_comm 2,record,List.getElem_cons_succ,List.getElem_ofFn] using paired_pair (F j).weight u t
  rw [entry_read F j _ hk,atPos]
  rw [atPos]
  exact (magnitude (hw j u t)).trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem encode_length (w : ℕ) : (encode F w).length =
    m+1+(v+n+width v w+3+v^2+m*(n*n+2)*(width v w+1)) := by
  simp [encode,header,wrap_length,rows_length]; omega

end WeightedCSP.Raw
