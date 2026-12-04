import Core.Av321Compiler
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
theorem hole_lt {n : ℕ} {i : ℕ} (hi : i < (holes n).length) :
    (holes n)[i]?.getD 0 < n*n := by
  rw [List.getElem?_eq_getElem hi]; simp only [Option.getD_some]
  have h := List.getElem_mem (l:=holes n) hi
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem hole_lt_hole {n i j : ℕ} (h : i<j) (hj : j < (holes n).length) :
    (holes n)[i]?.getD 0 < (holes n)[j]?.getD 0 := by
  rw [List.getElem?_eq_getElem (h.trans hj),List.getElem?_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter (fun i => i%n != 0)) i j _ _ h

def rk {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin (boardSize A)) :=
  rowKey (n*n) (holes n) i.val
def ck {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin (boardSize A)) :=
  colKey (n*n) (program A).length (holes n) i.val

theorem rk_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : StrictMono (rk A) := by
  intro i j h
  have hij : i.val<j.val := h
  simp only [rk,rowKey]
  split_ifs with a b b
  · exact hole_lt_hole hij b
  · have := hole_lt a; omega
  · omega
  · omega

theorem ck_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : StrictMono (ck A) := by
  intro i j h
  have hij : i.val<j.val := h
  have hj := j.isLt; unfold boardSize at hj
  simp only [ck,colKey]
  split_ifs with a b b
  · exact hij
  · omega
  · omega
  · apply Nat.add_lt_add_left
    apply hole_lt_hole <;> omega

theorem rk_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin (boardSize A)) :
    rk A i < (program A).length*(n*n+1)+n*n := by
  have hi := i.isLt; unfold boardSize at hi
  unfold rk rowKey; split_ifs with h
  · have := hole_lt h; omega
  · omega

def locals {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (σ : Perm (Fin (boardSize A))) :
    Set (Fin (boardSize A)) := {r | rk A r ≠ ck A (σ r)}

theorem local_shape {w r c : ℕ} {p : List (Op R)}
    (hn : keyedEntry w p r c ≠ 0) (ne : r≠c) :
    r/(w+1)=c/(w+1)+1 ∧ r%(w+1)<w ∧ c%(w+1)<w := by
  by_contra no; simp [keyedEntry,ne,no] at hn

/-- On the compiled board every inverted local pair has a pinned row between
the time slices. This statement includes pairs at arbitrary distance. -/
theorem supported_iff_sorted {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (σ : Perm (Fin (boardSize A))) (support : ∀ i, board A i (σ i) ≠ 0) :
    σ ∈ av _ ↔ StrictMonoOn σ (locals A σ) := by
  rw [avoids321_iff]
  apply guarded_tracks _ _ σ.injective
  · intro i hi j hj lt
    have e1 : rk A i = ck A (σ i) := not_ne_iff.mp hi
    have e2 : rk A j = ck A (σ j) := not_ne_iff.mp hj
    apply (ck_mono A).lt_iff_lt.mp
    rw [←e1,←e2]; exact rk_mono A lt
  · intro i hi j hj hij bad
    let w := n*n
    let b := w+1
    let T := (program A).length
    let c := ck A (σ i)
    let t := c/b
    have sh := local_shape (support i) hi
    change rk A i/b=t+1 ∧ rk A i%b<w ∧ c%b<w at sh
    have shift := Nat.div_add_mod' (rk A i) b
    have coeff := Nat.div_add_mod' c b
    change t*b+c%b=c at coeff
    rw [sh.1,Nat.succ_mul] at shift
    have bound := rk_bound A i
    change rk A i<T*b+w at bound
    have ht : t<T := by
      by_contra h; have := Nat.mul_le_mul_right b (Nat.le_of_not_gt h); dsimp [b] at *; omega
    have next := Nat.mul_le_mul_right b (show t+1≤T by omega)
    rw [Nat.succ_mul] at next
    let g : Fin (boardSize A) := ⟨(holes n).length+t*b,by change _<(holes n).length+T*b; dsimp [b] at *; omega⟩
    have rg : rk A g=t*b+w := by simp [rk,g,rowKey,w,b]
    have pin : rk A g=ck A (σ g) := by
      by_contra he
      have q := (local_shape (support g) he).2.1
      change rk A g%b<w at q
      rw [rg] at q
      have q' : (t*b+w)%b=w := by
        rw [Nat.mul_comm t b,Nat.mul_add_mod,Nat.mod_eq_of_lt (show w<b by simp [b])]
      omega
    refine ⟨g,(rk_mono A).lt_iff_lt.mp ?_,(ck_mono A).lt_iff_lt.mp ?_⟩
    · rw [rg]; calc
        t*b+w < t*b+b := Nat.add_lt_add_left (Nat.lt_succ_self w) _
        _ ≤ rk A i := by omega
    · rw [←pin,rg]; change c<_; omega
end
end Av321Compiler
