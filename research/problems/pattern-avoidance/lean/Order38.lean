import EvenSwitch37
import Mathlib.Algebra.CharP.Basic

namespace PermanentMod.Order38
open Finset Equiv
noncomputable section
open scoped Classical

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def restricted (A : Matrix ι ι R) (ok : Equiv.Perm ι → Prop) : R :=
  ∑ p : Equiv.Perm ι, if ok p then ((p.sign : ℤ) : R) * ∏ i,A i (p i) else 0

def detP (A : Matrix ι ι R) (P : ι → ι → Prop) (col : ι → ℕ) : R :=
  restricted A (fun p => ∀ i j,P i j → col (p i)<col (p j))

def chain {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪ Fin n) : R :=
  restricted A (fun p => StrictMono (p ∘ s))

def av321 {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : R :=
  restricted A (fun p => ¬ ∃ i j k, i<j ∧ j<k ∧ p k<p j ∧ p j<p i)

theorem parity_value (A : Matrix ι ι (ZMod 2)) (ok : Equiv.Perm ι → Prop) :
    restricted A ok=∑ p : Equiv.Perm ι, if ok p then ∏ i,A i (p i) else 0 := by
  apply sum_congr rfl
  intro p _
  rcases Int.units_eq_one_or p.sign with h|h <;> simp [h,show (-1:ZMod 2)=1 by decide]

variable {m : ℕ}
abbrev Port (m : ℕ) := Fin m × Bool
abbrev Node (m : ℕ) := Port m × Bool
/-- At each edge the four columns are left-0, right-1, left-1, right-0. -/
def offset : Bool → Bool → ℕ
  | false,false => 0
  | false,true => 2
  | true,false => 3
  | true,true => 1
def key (n : Node m) := 4*n.1.1.val + offset n.1.2 n.2
def portKey (i : Port m) := 2*i.1.val + i.2.toNat
def chainRel (i j : Node m) := i.2=false ∧ j.2=false ∧ portKey i.1<portKey j.1
def orderOK (p : Equiv.Perm (Node m)) := ∀ i j,chainRel i j → key (p i)<key (p j)
def independent (x : Port m → Bool) := ∀ e : Fin m, ¬(x (e,false)=true ∧ x (e,true)=true)

theorem local_constraint (a b : Bool) :
    offset false a<offset true b ↔ ¬(a=true ∧ b=true) := by cases a <;> cases b <;> decide

def step (s : Equiv.Perm (Port m)) : Equiv.Perm (Node m) where
  toFun z := if z.2 then (s z.1,false) else (z.1,true)
  invFun z := if z.2 then (z.1,false) else (s.symm z.1,true)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

def support (s : Equiv.Perm (Port m)) (p : Equiv.Perm (Node m)) :=
  ∀ z,p z=z ∨ p z=step s z
def synced (s : Equiv.Perm (Port m)) (x : Port m → Bool) := ∀ i,x (s i)=x i
def choose (s : Equiv.Perm (Port m)) (x : Port m → Bool) (n : Node m) :=
  EvenPair37.successor (step s) (fun z => x z.1) n

private theorem sync_step (s : Equiv.Perm (Port m)) {x : Port m → Bool} (h : synced s x) :
    Function.Bijective (choose s x) := by
  apply (EvenPair37.successor_bijective ..).2
  rintro ⟨i,b⟩
  cases b <;> simp [step,h i]

def encode (s : Equiv.Perm (Port m)) (x : Port m → Bool) (h : synced s x) :
    Equiv.Perm (Node m) := Equiv.ofBijective (choose s x) (sync_step s h)

private theorem encode_obs (s : Equiv.Perm (Port m)) (x : Port m → Bool) (h : synced s x)
    (i : Port m) : encode s x h (i,false)=(i,x i) := by
  cases u : x i <;> simp [encode,choose,EvenPair37.successor,step,u]

theorem encode_order (s : Equiv.Perm (Port m)) (x : Port m → Bool) (h : synced s x) :
    orderOK (encode s x h) ↔ independent x := by
  constructor
  · intro ok e
    have eq := ok ((e,false),false) ((e,true),false) (by simp [chainRel,portKey])
    rw [encode_obs,encode_obs] at eq
    exact (local_constraint ..).1 (by simpa [key] using eq)
  · intro hx
    rintro ⟨⟨e,a⟩,b⟩ ⟨⟨f,c⟩,d⟩ ⟨rfl,rfl,o⟩
    rw [encode_obs,encode_obs]
    change 2*e.val+a.toNat<2*f.val+c.toNat at o
    change 4*e.val+offset a (x (e,a))<4*f.val+offset c (x (f,c))
    by_cases eq : e=f
    · subst f
      cases a <;> cases c <;> simp_all [local_constraint]
      have hh := hx e
      cases a0 : x (e,false) <;> cases b0 : x (e,true) <;> simp_all
    · have ne : e.val≠f.val := fun hh => eq (Fin.ext hh)
      have small (u v : Bool) : offset u v<4 := by cases u <;> cases v <;> decide
      have := small a (x (e,a)); have := small c (x (f,c))
      cases a <;> cases c <;> simp_all <;> omega

private theorem step_moves (s : Equiv.Perm (Port m)) (z : Node m) : step s z≠z := by
  rcases z with ⟨i,b⟩; cases b <;> simp [step]

private theorem decode (s : Equiv.Perm (Port m)) (p : Equiv.Perm (Node m)) (hp : support s p) :
    ∃ x : Port m → Bool,∃ h : synced s x,encode s x h=p := by
  let bits (z : Node m) := decide (p z≠z)
  have eq : EvenPair37.successor (step s) bits=p := by
    funext z; rcases hp z with e|e
    · simp [EvenPair37.successor,bits,e]
    · simp [EvenPair37.successor,bits,e,step_moves]
  have fix := (EvenPair37.successor_bijective (step s) bits).mp (eq ▸ p.bijective)
  let x (i : Port m) := bits (i,false)
  have localBit (i : Port m) : bits (i,true)=x i := fix (i,false)
  have h : synced s x := fun i => (fix (i,true)).trans (localBit i)
  refine ⟨x,h,?_⟩
  apply Equiv.ext; intro z
  rw [← congrFun eq z]
  change EvenPair37.successor (step s) (fun n => x n.1) z=_
  rcases z with ⟨i,b⟩; cases b
  · rfl
  · simp only [EvenPair37.successor,localBit]

def binaryMatrix (s : Equiv.Perm (Port m)) : Matrix (Node m) (Node m) (ZMod 2) :=
  fun i j => if j=i ∨ j=step s i then 1 else 0

abbrev Assignments (s : Equiv.Perm (Port m)) := {x : Port m → Bool // synced s x ∧ independent x}

theorem chain_reduction (s : Equiv.Perm (Port m)) :
    detP (binaryMatrix s) chainRel key=(Fintype.card (Assignments s) : ZMod 2) := by
  classical
  let f (x : Assignments s) := encode s x.val x.property.1
  have inj : Function.Injective f := by
    intro x y h; apply Subtype.ext; funext i
    have hh := congrArg (fun (p : Equiv.Perm (Node m)) => (p (i,false)).2) h
    simpa [f,encode_obs] using hh
  have prod (p : Equiv.Perm (Node m)) :
      (∏ i,binaryMatrix s i (p i))=(if support s p then 1 else 0) := by
    by_cases h : support s p
    · simp [binaryMatrix,if_pos (h _),h]
    · unfold support at h; push_neg at h
      obtain ⟨i,hi,hj⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [binaryMatrix,hi,hj]),if_neg]
      exact fun hh => (hh i).elim hi hj
  unfold detP
  rw [parity_value]
  change (∑ p,if orderOK p then ∏ i,binaryMatrix s i (p i) else 0)=_
  simp_rw [prod]
  symm
  rw [show (Fintype.card (Assignments s) : ZMod 2)=∑ _ : Assignments s,1 by simp]
  apply Fintype.sum_of_injective f inj
  · intro p hp
    by_cases ok : orderOK p
    · by_cases su : support s p
      · exfalso
        obtain ⟨x,h,rfl⟩ := decode s p su
        exact hp ⟨⟨x,h,(encode_order s x h).1 ok⟩,rfl⟩
      · simp [ok,su]
    · simp [ok]
  · intro x
    have ok := (encode_order s x.val x.property.1).2 x.property.2
    have su : support s (f x) := by
      intro z
      change (if x.val z.1 then _ else _)=_ ∨ (if x.val z.1 then _ else _)=_
      cases h : x.val z.1 <;> simp [h]
    change 1=if orderOK (f x) then (if support s (f x) then 1 else 0) else 0
    rw [if_pos ok,if_pos su]

#print axioms parity_value
#print axioms encode_order
#print axioms chain_reduction

end
end PermanentMod.Order38
