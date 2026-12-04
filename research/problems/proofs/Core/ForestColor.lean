import Core.ForestRecognizer
import Core.GridCycleWalls
import Mathlib.Order.PiLex
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls
abbrev Cell (a b : ℕ) := Fin a × Fin b
variable {a b n : ℕ}
def code (z : Cell a b) := z.1.val*b+z.2.val
theorem code_inj : Function.Injective (@code a b) := by
  rintro ⟨x,y⟩ ⟨i,j⟩ e
  change x.val*b+y.val=i.val*b+j.val at e
  have t : x.val=i.val := by
    have h:=congrArg (·/b) e
    simpa [Nat.mul_comm _ b,Nat.mul_add_div (Nat.zero_lt_of_lt y.isLt),Nat.div_eq_of_lt y.isLt,
      Nat.div_eq_of_lt j.isLt] using h
  rw [t] at e;exact Prod.ext (Fin.ext t) (Fin.ext (Nat.add_left_cancel e))
def rx (s : Fin a → Bool) : Axis (Cell a b) := ⟨fun c=>c.1.val,fun c=>s c.1⟩
def cy (s : Fin b → Bool) : Axis (Cell a b) := ⟨fun c=>c.2.val,fun c=>s c.2⟩
theorem rx_ok (s : Fin a → Bool) : Coherent (rx (b:=b) s) := fun _ _ h=>congrArg s (Fin.ext h)
theorem cy_ok (s : Fin b → Bool) : Coherent (cy (a:=a) s) := fun _ _ h=>congrArg s (Fin.ext h)

def forward {α} (x : Axis α) (u v : α) : Bool :=
  decide (x.strip u<x.strip v) || (decide (x.strip u=x.strip v) && !x.negative v)
theorem forward_eq {α} (x : Axis α) (co : Coherent x) (w : Fin n → α) {i j : Fin n} (lt : i<j) :
    forward x (w i) (w j)=decide (axisRank x w i<axisRank x w j) := by
  classical
  have ne := (axisRank x w).injective.ne lt.ne
  have eq := (rank_lt x co w j i).trans (key_lt co w lt)
  have bool : forward x (w i) (w j) = !decide (back x (w i) (w j)) := by
    rcases lt_trichotomy (x.strip (w i)) (x.strip (w j)) with h|h|h <;> cases k:x.negative (w j) <;>
      simp_all [forward,back] <;> omega
  rw [bool,←eq]; rcases lt_or_gt_of_ne ne with l|l <;> simp [l,l.not_gt]
/-- Pair constraints expressed in physical row and value order. -/
def pairOK (M : Fin a → Fin b → Option Bool) (u v : Cell a b) (r c : Bool) : Bool :=
  (if r then decide (u.1≤v.1) else decide (v.1≤u.1)) &&
  (if c then decide (u.2≤v.2) else decide (v.2≤u.2)) &&
  (decide (u≠v) || decide (M u.1 u.2=some (r ^^ c)))
theorem pair_swap (M : Fin a → Fin b → Option Bool) (u v : Cell a b) (r c : Bool) :
    pairOK M v u (!r) (!c)=pairOK M u v r c := by
  cases r <;> cases c <;> by_cases e:u=v <;> simp_all [pairOK,ne_comm]
def Grids (M : Fin a → Fin b → Option Bool) (p : PermN n) (f : Fin n → Cell a b) :=
  (∀ i,(M (f i).1 (f i).2).isSome) ∧ ∀ i j,i≠j →
    pairOK M (f i) (f j) (decide (i<j)) (decide (p i<p j))=true

theorem grids_iff (M : Fin a → Fin b → Option Bool) (p : PermN n) (f : Fin n → Cell a b) :
    Grids M p f ↔ Fits M p (fun i=>(f i).1) (fun j=>(f (p.symm j)).2) := by
  constructor
  · rintro ⟨occ,h⟩
    refine ⟨?_,?_,?_⟩
    · intro i j le;rcases le.eq_or_lt with rfl|lt
      · rfl
      · have v:=h i j lt.ne
        simp only [pairOK,lt,decide_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at v
        exact v.1.1
    · intro i j le;rcases le.eq_or_lt with rfl|lt
      · rfl
      · have v:=h (p.symm i) (p.symm j) (p.symm.injective.ne lt.ne)
        simp only [pairOK,Equiv.apply_symm_apply,lt,decide_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at v
        exact v.1.2
    · intro i j ex ey;simp only [Equiv.symm_apply_apply] at ey ⊢
      obtain ⟨s,hs⟩:=Option.isSome_iff_exists.mp (occ i)
      refine ⟨s,hs,fun lt=>?_⟩
      have z:=h i j lt.ne
      have eq := Prod.ext ex ey
      have ne := p.injective.ne lt.ne
      simp only [pairOK,Bool.and_eq_true] at z
      have last:=z.2
      simp only [eq,ne_self_iff_false,decide_false,Bool.false_or,lt,decide_true,Bool.true_xor,
        decide_eq_true_eq] at last
      rw [←eq,hs] at last
      cases s with
      | true =>
        change p j<p i
        apply lt_of_le_of_ne _ ne.symm
        by_contra! bad
        simp [bad] at last
      | false =>
        change p i<p j
        by_contra bad;simp [bad] at last
  · rintro ⟨mx,my,fit⟩
    have z (i j) (eq : f i=f j) := fit i j (congrArg Prod.fst eq)
      (by simpa only [Equiv.symm_apply_apply] using congrArg Prod.snd eq)
    refine ⟨fun i=>?_,fun i j ne=>?_⟩
    · obtain ⟨s,h,_⟩:=z i i rfl;simpa using Option.isSome_iff_exists.mpr ⟨s,by simpa using h⟩
    · have my' (k l : Fin n) (le:p k≤p l) : (f k).2≤(f l).2 := by simpa using my le
      have inc (k l : Fin n) (lt : k<l) :
          pairOK M (f k) (f l) true (decide (p k<p l))=true := by
        simp only [pairOK,Bool.and_eq_true,↓reduceIte,decide_eq_true_eq]
        refine ⟨⟨mx lt.le,?_⟩,?_⟩
        · by_cases h:p k<p l
          · simpa [h] using my' _ _ h.le
          · simpa [h] using my' _ _ (le_of_not_gt h)
        · by_cases e:f k=f l
          · obtain ⟨s,hs,ord⟩:=z k l e
            have tt:=ord lt
            simp only [Equiv.symm_apply_apply] at hs
            cases s with
            | false => have a : p k<p l:=tt; simp [←e,hs,a]
            | true => have a : p l<p k:=tt; simp [←e,hs,a.not_gt]
          · simp [e]
      rcases lt_or_gt_of_ne ne with l|l
      · simpa only [l,decide_true] using inc i j l
      · have rev : decide (p i<p j) = !decide (p j<p i) := by
          have nn:=(p.injective.ne ne);rcases lt_or_gt_of_ne nn with h|h <;> simp [h,h.not_gt]
        rw [rev,show decide (i<j) = !true by simp [l.not_gt],pair_swap]
        exact inc j i l
theorem grid_iff (M : Fin a → Fin b → Option Bool) (p : PermN n) :
    p∈grid M n ↔ ∃ f,Grids M p f := by
  simp only [grid,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,y,fit⟩;refine ⟨fun i=>(x i,y (p i)),(grids_iff ..).mpr ?_⟩;simpa using fit
  · rintro ⟨f,h⟩;exact ⟨_,_,(grids_iff ..).mp h⟩
end ForestGrid
