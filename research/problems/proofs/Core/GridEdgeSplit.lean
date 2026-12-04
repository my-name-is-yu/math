import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

/-! Subdivide a single bipartite edge into a path of length three. The old
permutation determines uniquely which alternating matching to use on the path. -/
namespace GridEdgeSplit
open Equiv Finset
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def board (A : Matrix ι ι R) (i j : ι) : Matrix (Option ι) (Option ι) R
  | none, none => 1
  | none, some y => if y=j then 1 else 0
  | some x, none => if x=i then A i j else 0
  | some x, some y => if x=i ∧ y=j then 0 else A x y

def port (i j : ι) (p : Perm ι) : Option ι := if p i=j then some j else none

def lift (i j : ι) (p : Perm ι) : Perm (Option ι) :=
  Perm.decomposeOption.symm (port i j p,p)

omit [Fintype ι] in
theorem lift_injective (i j : ι) : Function.Injective (lift i j) := by
  intro p q hp
  exact congrArg Prod.snd (Perm.decomposeOption.symm.injective hp)

omit [Fintype ι] in
private theorem on_none (i j : ι) (p : Perm ι) : lift i j p none=port i j p := by
  simp [lift,Perm.decomposeOption_symm_apply]

omit [Fintype ι] in
private theorem on_some (i j x : ι) (p : Perm ι) :
    lift i j p (some x) = if x=i ∧ p i=j then none else some (p x) := by
  by_cases hit : p i=j
  · have ix : p x=j ↔ x=i := by rw [←hit,p.injective.eq_iff]
    by_cases h : x=i
    · subst x; simp [lift,port,hit,Perm.decomposeOption_symm_apply]
    · have ne := mt ix.mp h
      simp [lift,port,hit,h,Perm.decomposeOption_symm_apply,swap_apply_of_ne_of_ne,ne]
  · simp [lift,port,hit,Perm.decomposeOption_symm_apply]

omit [Fintype ι] in
theorem old_entry (A : Matrix ι ι R) (i j : ι) (p : Perm ι) (x : ι) :
    board A i j (some x) (lift i j p (some x))=A x (p x) := by
  rw [on_some]; by_cases hx : x=i
  · subst x; by_cases hp : p i=j <;> simp [board,hp]
  · simp [hx,board]

theorem weight (A : Matrix ι ι R) (i j : ι) (p : Perm ι) :
    (∏ x,board A i j x (lift i j p x)) = ∏ x,A x (p x) := by
  rw [Fintype.prod_option]
  have h : board A i j none (lift i j p none)=1 := by
    rw [on_none]; by_cases h : p i=j <;> simp [port,h,board]
  rw [h,one_mul]; exact prod_congr rfl (fun x _ => old_entry A i j p x)

theorem sign (i j : ι) (p : Perm ι) :
    (lift i j p).sign = (if p i=j then -1 else 1)*p.sign := by
  by_cases h : p i=j <;> simp [lift,port,h,Perm.decomposeOption_symm_apply]

omit [Fintype ι] in
/-- Every supported permutation contracts uniquely. Numeric zero entries may
remove terms, and no integral-domain assumption is needed. -/
theorem unique_contraction (A : Matrix ι ι R) (i j : ι) (q : Perm (Option ι))
    (hq : ∀ x, board A i j x (q x) ≠ 0) : ∃! p,lift i j p=q := by
  let d := Perm.decomposeOption q
  let p := d.2
  have repr : Perm.decomposeOption.symm (d.1,p)=q := Perm.decomposeOption.symm_apply_apply q
  have ex (x) := congrArg (fun e : Perm (Option ι) => e x) repr.symm
  have H : d.1=port i j p := by
    cases e : d.1 with
    | none =>
      have di : q (some i)=some (p i) := by simpa [e,Perm.decomposeOption_symm_apply] using ex (some i)
      have nz := hq (some i)
      have miss : p i≠j := by intro hit; simp [di,board,hit] at nz
      simp [port,miss]
    | some y =>
      have dn : q none=some y := by simpa [e,Perm.decomposeOption_symm_apply] using ex none
      have nz := hq none
      have hy : y=j := by by_contra h; simp [dn,board,h] at nz
      subst y
      have dy : q (some (p.symm j))=none := by
        simpa [e,Perm.decomposeOption_symm_apply] using ex (some (p.symm j))
      have nz' := hq (some (p.symm j))
      have hi : p.symm j=i := by by_contra h; simp [dy,board,h] at nz'
      have hit : p i=j := by rw [←hi]; simp
      simp [port,hit]
  have he : lift i j p=q := by simpa [lift,←H] using repr
  exact ⟨p,he,fun y hy => lift_injective i j (hy.trans he.symm)⟩

/-- Iterate on the first piece of the old edge. After h insertions the path
has length 2h+1 and every original row/column keeps its name under some. -/
def Idx (ι : Type*) : ℕ → Type _
  | 0 => ι
  | h+1 => Option (Idx ι h)

instance idxFin (ι : Type*) [Fintype ι] : (h : ℕ) → Fintype (Idx ι h)
  | 0 => inferInstanceAs (Fintype ι)
  | h+1 => letI := idxFin ι h; inferInstanceAs (Fintype (Option (Idx ι h)))
instance idxEq (ι : Type*) [DecidableEq ι] : (h : ℕ) → DecidableEq (Idx ι h)
  | 0 => inferInstanceAs (DecidableEq ι)
  | h+1 => letI := idxEq ι h; inferInstanceAs (DecidableEq (Option (Idx ι h)))

def src (i : ι) : (h : ℕ) → Idx ι h
  | 0 => i
  | h+1 => some (src i h)
def dst (j : ι) : (h : ℕ) → Idx ι h
  | 0 => j
  | _+1 => none

def pathBoard (A : Matrix ι ι R) (i j : ι) : (h : ℕ) → Matrix (Idx ι h) (Idx ι h) R
  | 0 => A
  | h+1 => board (pathBoard A i j h) (src i h) (dst j h)
def pathLift (i j : ι) (p : Perm ι) : (h : ℕ) → Perm (Idx ι h)
  | 0 => p
  | h+1 => lift (src i h) (dst j h) (pathLift i j p h)

omit [Fintype ι] in
private theorem uses_path (i j : ι) (p : Perm ι) (h : ℕ) :
    pathLift i j p h (src i h)=dst j h ↔ p i=j := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change lift _ _ _ (some _) = none ↔ _
    rw [on_some]; simp [ih]

theorem path_weight (A : Matrix ι ι R) (i j : ι) (p : Perm ι) (h : ℕ) :
    (∏ x,pathBoard A i j h x (pathLift i j p h x))=∏ x,A x (p x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact (weight ..).trans ih

theorem path_sign (i j : ι) (p : Perm ι) (h : ℕ) :
    (pathLift i j p h).sign = (if p i=j then (-1 : ℤˣ)^h else 1)*p.sign := by
  induction h with
  | zero => simp [pathLift]; rfl
  | succ h ih =>
    change (lift _ _ _).sign=_
    erw [sign (src i h) (dst j h) (pathLift i j p h)]; by_cases hit : p i=j
    · simp [if_pos ((uses_path i j p h).mpr hit),hit,ih,pow_succ,mul_left_comm,mul_comm,mul_assoc]
    · simp [if_neg (mt (uses_path i j p h).mp hit),hit,ih]

omit [Fintype ι] in
theorem path_injective (i j : ι) (h : ℕ) : Function.Injective (fun p => pathLift i j p h) := by
  induction h with
  | zero => exact fun _ _ eq => eq
  | succ h ih => exact (lift_injective ..).comp ih

omit [Fintype ι] in
theorem path_contraction (A : Matrix ι ι R) (i j : ι) (h : ℕ) (q : Perm (Idx ι h))
    (hq : ∀ x,pathBoard A i j h x (q x)≠0) : ∃! p,pathLift i j p h=q := by
  induction h with
  | zero => exact ⟨q,rfl,fun _ he => he⟩
  | succ h ih =>
    obtain ⟨v,vq,_⟩ := unique_contraction (pathBoard A i j h) (src i h) (dst j h) q hq
    obtain ⟨p,pv,_⟩ := ih v (fun x => by
      have z := hq (some x); rw [←vq] at z; exact (old_entry (pathBoard A i j h) (src i h) (dst j h) v x) ▸ z)
    refine ⟨p,?_,?_⟩
    · change lift _ _ (pathLift i j p h)=q; rw [pv,vq]
    · intro p' he; apply path_injective i j (h+1)
      change lift _ _ (pathLift i j p' h)=lift _ _ (pathLift i j p h)
      rw [pv,vq]; exact he

end
end GridEdgeSplit
