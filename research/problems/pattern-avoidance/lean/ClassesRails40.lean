import ClassesEvent40
import EvenSwitch37
import Mathlib.GroupTheory.Perm.Sign

namespace PermanentMod.Event40.Schedule
open Equiv
variable {v m : ℕ} (s : Schedule v m)

-- Which baseline point uses the same endpoint when the vertex bit is toggled?
def rm (i : ℕ) := if i%2=0 then i-1 else i+1
def cm (n i : ℕ) := if i%2=0 then min (i+1) (n-1) else i-1
theorem odd_len (a : Fin v) : s.len a%2=1 ∧ 7≤s.len a := by unfold len; omega
private theorem rbound {n i : ℕ} (hn : n%2=1) (hi : i<n) : rm i<n := by
  unfold rm; split <;> omega
private theorem cbound {n i : ℕ} (hn : n%2=1) (hi : i<n) : cm n i<n := by
  unfold cm; split <;> omega

def move (row : Bool) (x : Fin v → Bool) : s.Slot → s.Slot
  | .inr t => .inr t
  | .inl ⟨a,i⟩ => .inl ⟨a,if x a then
        if row then ⟨rm i,rbound (s.odd_len a).1 i.isLt⟩
        else ⟨cm (s.len a) i,cbound (s.odd_len a).1 i.isLt⟩
      else i⟩

private theorem rr (i : ℕ) : rm (rm i)=i := by
  unfold rm; split_ifs <;> omega
private theorem cc {i n : ℕ} (hn : n%2=1) (hi : i<n) : cm n (cm n i)=i := by
  unfold cm; split_ifs <;> omega

theorem move_twice (r x) (p : s.Slot) : s.move r x (s.move r x p)=p := by
  rcases p with ⟨a,i⟩|g
  · cases h : x a <;> cases r <;> simp [move,h] <;> apply Fin.ext
    · exact cc (s.odd_len a).1 i.isLt
    · exact rr i
  · rfl

def shift (r : Bool) (x : Fin v → Bool) : Perm s.Slot := ⟨s.move r x,s.move r x,s.move_twice r x,s.move_twice r x⟩
def flip (x : Fin v → Bool) : Perm s.Slot := (s.shift true x).trans (s.shift false x)
def turn := s.flip (fun _ => true)

-- Reading either matching of a vertex cycle has the same sign. Reversing
-- the local time labels conjugates the two involutions.
def revSlot : s.Slot → s.Slot
  | .inr g => .inr g
  | .inl ⟨a,i⟩ => .inl ⟨a,i.rev⟩
def mirror : Perm s.Slot where
  toFun := s.revSlot
  invFun := s.revSlot
  left_inv p := by rcases p with ⟨a,i⟩|t <;> simp [revSlot]
  right_inv p := by rcases p with ⟨a,i⟩|t <;> simp [revSlot]

theorem conjugate (x) (p : s.Slot) :
    s.mirror (s.shift true x p)=s.shift false x (s.mirror p) := by
  rcases p with ⟨a,i⟩|t
  · have hn := (s.odd_len a).1
    have hi := i.isLt
    cases eq : x a <;> simp [shift,move,mirror,revSlot,eq]
    apply Fin.ext
    simp only [Fin.rev,Fin.val_mk]
    unfold rm cm
    split_ifs <;> omega
  · rfl

theorem sign_flip (x : Fin v → Bool) : (s.flip x).sign=1 := by
  classical
  have eq := Equiv.Perm.sign_eq_sign_of_equiv _ _ (s.mirror) (s.conjugate x)
  change ((s.shift false x)*(s.shift true x)).sign=1
  rw [map_mul,eq]
  rcases Int.units_eq_one_or (s.shift false x).sign with h|h <;> simp [h]

private theorem invariant {n : ℕ} (hn : n%2=1) (pos : 3≤n) (b : Fin n → Bool)
    (fixed : ∀ i : Fin n, b ⟨cm n (rm i),cbound hn (rbound hn i.isLt)⟩=b i) :
    ∀ i, b i = b ⟨0,by omega⟩ := by
  intro i
  have go (k : ℕ) (hk : k<n) : b ⟨k,hk⟩=b ⟨0,by omega⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases zero : k=0
      · subst k; rfl
      by_cases one : k=1
      · subst k
        have h := fixed ⟨0,by omega⟩
        convert h using 2
        apply Fin.ext; dsimp [rm,cm]; omega
      have lt : k-2<k := by omega
      have hi := ih (k-2) lt (by omega)
      by_cases ev : k%2=0
      · have eq : cm n (rm k)=k-2 := by unfold rm cm; split_ifs <;> omega
        have h := fixed ⟨k,hk⟩
        exact (h.symm.trans (congrArg b (Fin.ext eq))).trans hi
      · have eq : cm n (rm (k-2))=k := by unfold rm cm; split_ifs <;> omega
        have h := fixed ⟨k-2,by omega⟩
        exact ((congrArg b (Fin.ext eq)).symm.trans h).trans hi
  exact go i i.isLt

def supported (p : Perm s.Slot) := ∀ i,p i=i ∨ p i=s.turn i

theorem support_flip (x : Fin v → Bool) : s.supported (s.flip x) := by
  rintro (⟨a,i⟩|g)
  · cases h : x a <;> simp [flip,turn,shift,move,h]
  · left; rfl

theorem support_decode (p : Perm s.Slot) (hp : s.supported p) :
    ∃ x : Fin v → Bool,s.flip x=p := by
  classical
  let b (z : s.Slot) := decide (p z≠z)
  have val : EvenPair37.successor s.turn b=p := by
    funext z
    rcases hp z with h|h
    · simp [EvenPair37.successor,b,h]
    · by_cases eq : p z=z <;> simp [EvenPair37.successor,b,eq,h.symm]
  have fx := (EvenPair37.successor_bijective s.turn b).mp (val ▸ p.bijective)
  let x (a : Fin v) := b (.inl ⟨a,⟨0,by have := (s.odd_len a).2; omega⟩⟩)
  have g (a : Fin v) (i : Fin (s.len a)) : b (.inl ⟨a,i⟩)=x a :=
    invariant (s.odd_len a).1 (by have := (s.odd_len a).2; omega) (fun j => b (.inl ⟨a,j⟩))
      (fun j => fx (.inl ⟨a,j⟩)) i
  refine ⟨x,Equiv.ext fun z => ?_⟩
  rw [←congrFun val z]
  rcases z with ⟨a,i⟩|t
  · simp only [EvenPair37.successor,g]
    cases h : x a <;> simp [flip,turn,shift,move,h]
  · simp [EvenPair37.successor,flip,turn,shift,move]

theorem distinct_flip : Function.Injective s.flip := by
  intro x y eq
  funext a
  let z : s.Slot := .inl ⟨a,⟨0,by have := (s.odd_len a).2; omega⟩⟩
  have e := Equiv.congr_fun eq z
  have hn := (s.odd_len a).2
  cases ex : x a <;> cases ey : y a <;> try rfl
  all_goals
    exfalso
    simp [z,flip,shift,move,ex,ey] at e
    dsimp [cm,rm] at e; omega
#print axioms support_decode
#print axioms sign_flip
end PermanentMod.Event40.Schedule
