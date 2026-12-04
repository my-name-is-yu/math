import Core.GridCycleTarget

namespace CyclicGrid.Paths
open Equiv Finset GridEdgeSplit
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Iterating the one-edge subdivision preserves the entry of each old row
on the lifted matching, even over a ring with zero divisors. -/
theorem entry (A : Matrix ι ι R) (i j : ι) (p : Perm ι) (x : ι) (h : ℕ) :
    pathBoard A i j h (src x h) (pathLift i j p h (src x h))=A x (p x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact (old_entry ..).trans ih

def Vert (ι : Type*) (h : ℕ) : ℕ → Type _
  | 0 => ι
  | k+1 => Idx (Vert ι h k) h
instance vFin (ι : Type*) [Fintype ι] (h : ℕ) : (k : ℕ) → Fintype (Vert ι h k)
  | 0 => inferInstanceAs (Fintype ι)
  | k+1 => letI := vFin ι h k; idxFin (Vert ι h k) h
instance vEq (ι : Type*) [DecidableEq ι] (h : ℕ) : (k : ℕ) → DecidableEq (Vert ι h k)
  | 0 => inferInstanceAs (DecidableEq ι)
  | k+1 => letI := vEq ι h k; idxEq (Vert ι h k) h

def insertOld (h : ℕ) (i : ι) : (k : ℕ) → Vert ι h k
  | 0 => i
  | k+1 => src (insertOld h i k) h

/-- Process edges right-to-left. Disjoint internal vertices are created even
where original edges share a source or target. -/
def board (h : ℕ) (A : Matrix ι ι R) : (es : List (ι × ι)) →
    Matrix (Vert ι h es.length) (Vert ι h es.length) R
  | [] => A
  | e::es => pathBoard (board h A es) (insertOld h e.1 es.length) (insertOld h e.2 es.length) h

def lift (h : ℕ) (p : Perm ι) : (es : List (ι × ι)) → Perm (Vert ι h es.length)
  | [] => p
  | e::es => pathLift (insertOld h e.1 es.length) (insertOld h e.2 es.length) (lift h p es) h

theorem weight (h : ℕ) (A : Matrix ι ι R) (es : List (ι × ι)) (p : Perm ι) :
    (∏ x,board h A es x (lift h p es x))=∏ i,A i (p i) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact (path_weight ..).trans ih

theorem sign (h : ℕ) (even : Even h) (es : List (ι × ι)) (p : Perm ι) :
    (lift h p es).sign=p.sign := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hs := path_sign (insertOld h e.1 es.length) (insertOld h e.2 es.length) (lift h p es) h
    simp only [even.neg_one_pow,ite_self,one_mul,ih] at hs; exact hs

theorem injective (h : ℕ) (es : List (ι × ι)) : Function.Injective (fun p => lift h p es) := by
  induction es with
  | nil => exact fun _ _ eq => eq
  | cons e es ih => exact (path_injective ..).comp ih

theorem contraction (h : ℕ) (A : Matrix ι ι R) (es : List (ι × ι))
    (q : Perm (Vert ι h es.length)) (nz : ∀ x,board h A es x (q x)≠0) :
    ∃! p,lift h p es=q := by
  induction es with
  | nil => exact ⟨q,rfl,fun _ he => he⟩
  | cons e es ih =>
    let i := insertOld h e.1 es.length
    let j := insertOld h e.2 es.length
    obtain ⟨v,vq,_⟩ := path_contraction (board h A es) i j h q nz
    have hv (x) : board h A es x (v x)≠0 := by
      have z := nz (src x h)
      rw [←vq] at z
      exact (entry (board h A es) i j v x h) ▸ z
    obtain ⟨p,pv,_⟩ := ih v hv
    have hp : lift h p (e::es)=q := by change pathLift i j _ h=q; rw [pv,vq]
    exact ⟨p,hp,fun z hz => injective h _ (hz.trans hp.symm)⟩

theorem card_idx (ι : Type*) [Fintype ι] (h : ℕ) :
    Fintype.card (Idx ι h)=Fintype.card ι+h := by
  induction h with
  | zero => rfl
  | succ h ih => change Fintype.card (Option (Idx ι h))=_; rw [Fintype.card_option,ih];omega

theorem card (h k : ℕ) : Fintype.card (Vert ι h k)=Fintype.card ι+k*h := by
  induction k with
  | zero => simp [Vert]; rfl
  | succ k ih =>
    change Fintype.card (Idx (Vert ι h k) h)=_
    erw [card_idx,ih];rw [Nat.succ_mul];omega

private theorem path_mem (A : Matrix ι ι R) (i j : ι)
    (good : ∀ x y,A x y∈({0,1,-1} : Set R)) (h : ℕ) (x y : Idx ι h) :
    pathBoard A i j h x y∈({0,1,-1} : Set R) := by
  induction h with
  | zero => exact good _ _
  | succ h ih =>
    cases x <;> cases y <;> simp only [pathBoard,GridEdgeSplit.board]
    all_goals try split
    all_goals first | apply ih | simp

theorem ternary (h : ℕ) (A : Matrix ι ι R) (good : ∀ x y,A x y∈({0,1,-1} : Set R))
    (es : List (ι × ι)) (x y : Vert ι h es.length) : board h A es x y∈({0,1,-1} : Set R) := by
  induction es with
  | nil => exact good _ _
  | cons e es ih => exact path_mem _ _ _ ih _ _ _

end
end CyclicGrid.Paths
