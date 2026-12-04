import ClassesWindow41
import Mathlib.GroupTheory.Perm.Fin
import ClassesWire39
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m)
abbrev Lane (k : ℕ) := Fin (2*k+1)
abbrev Cell (s : Schedule v m) (k : ℕ) := s.Slot × Lane k

def rotor (x : Fin v → Bool) (p : s.Slot) : Perm (Lane k) := match p with
  | .inl ⟨a,i⟩ => if x a=true ∧ i.val=0 then finRotate _ else 1
  | .inr _ => 1

def turn (x : Fin v → Bool) : Perm (Cell s k) :=
  (Equiv.prodCongrRight (rotor s x)).trans (Equiv.prodCongrLeft (fun _ : Lane k => s.flip x))

theorem turn_at (x : Fin v → Bool) (p : s.Slot) (l : Lane k) :
    turn s x (p,l)=(s.flip x p, rotor s x p l) := rfl

theorem sign_turn (x : Fin v → Bool) : (turn (k:=k) s x).sign=1 := by
  have e (p : s.Slot) : (rotor (k:=k) s x p).sign=1 := by
    rcases p with ⟨a,i⟩|g
    · simp only [rotor]; split <;> simp [sign_finRotate,pow_mul]
    · simp [rotor]
  simp [turn,Perm.sign_trans,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,s.sign_flip,e]

private theorem cast_iff (i : Fin (s.len a)) :
    ∃ j : Fin (s.len a), s.turn (.inl ⟨a,i⟩)=.inl ⟨a,j⟩ := ⟨_,rfl⟩
private def loc (a : Fin v) : Perm (Fin (s.len a)) :=
  let f := fun i => (cast_iff s i).choose
  have hf (i) : s.turn (.inl ⟨a,i⟩)=.inl ⟨a,f i⟩ := (cast_iff s i).choose_spec
  have hi : Function.Injective f := by
    intro i j h; have e := s.turn.injective ((hf i).trans ((congrArg (fun l : Fin (s.len a) => (Sum.inl ⟨a,l⟩ : s.Slot)) h).trans (hf j).symm))
    simpa using e
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)

private theorem loc_at (a : Fin v) (i : Fin (s.len a)) :
    s.turn (.inl ⟨a,i⟩)=.inl ⟨a,loc s a i⟩ := (cast_iff s i).choose_spec

private theorem local_const {n : ℕ} (hn : n%2=1) (pos : 3≤n) (b : Fin n → Bool)
    (fixed : ∀ i j : Fin n, j.val=cm n (rm i) → b j=b i) :
    ∀ i, b i = b ⟨0,by omega⟩ := by
  intro i
  have go (k : ℕ) (hk : k<n) : b ⟨k,hk⟩=b ⟨0,by omega⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases zero : k=0
      · subst k; rfl
      by_cases one : k=1
      · subst k; apply fixed; dsimp [rm,cm]; omega
      have hi := ih (k-2) (by omega) (by omega)
      by_cases ev : k%2=0
      · apply Eq.trans _ hi; symm; apply fixed; dsimp [rm,cm]; split_ifs <;> omega
      · apply Eq.trans _ hi; apply fixed; dsimp [rm,cm]; split_ifs <;> omega
  exact go i i.isLt

/-- A permutation cannot change the sum of a finite vector at just one coordinate. -/
private theorem one_exception {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α)
    (b : α → Bool) (a : α) (h : ∀ i,i≠a → b (p i)=b i) : ∀ i,b (p i)=b i := by
  intro i; by_cases eq : i=a
  · subst i
    let w (i : α) : ℕ := (b i).toNat
    have hsum := Equiv.sum_comp p w
    rw [←sum_erase_add _ _ (mem_univ a),←sum_erase_add _ w (mem_univ a)] at hsum
    have same : (∑ i ∈ univ.erase a, w (p i))=∑ i ∈ univ.erase a,w i := by
      apply sum_congr rfl; intro i hi; simp [w,h i (mem_erase.mp hi).1]
    have eq : w (p a)=w a := by omega
    cases z : b (p a) <;> cases z' : b a <;> simp_all [w]
  · exact h _ eq

theorem decode (p : Perm (Cell s k)) (ok : ∀ i,p i=i ∨ p i=turn s (fun _=>true) i) :
    ∃ x,turn s x=p := by
  let T := turn (k:=k) s (fun _=>true)
  let z (i : Cell s k) := decide (p i≠i)
  have val : EvenPair37.successor T z=p := by
    funext i; rcases ok i with h|h
    · simp [EvenPair37.successor,z,h]
    · by_cases e : p i=i <;> simp [EvenPair37.successor,z,e,T,h.symm]
  have fx := (EvenPair37.successor_bijective T z).mp (val ▸ p.bijective)
  let zero (a : Fin v) : Fin (s.len a) := ⟨0,by have := (s.odd_len a).2; omega⟩
  let x (a : Fin v) := z (.inl ⟨a,zero a⟩,0)
  have const (a : Fin v) (l : Lane k) (i : Fin (s.len a)) :
      z (.inl ⟨a,i⟩,l)=z (.inl ⟨a,zero a⟩,l) := by
    let b (i : Fin (s.len a)) := z (.inl ⟨a,i⟩,l)
    have h (i) (ne : i≠zero a) : b (loc s a i)=b i := by
      have neq : i.val≠0 := fun e => ne (Fin.ext e)
      have e := fx (.inl ⟨a,i⟩,l)
      change z (s.turn (.inl ⟨a,i⟩), rotor s (fun _=>true) (.inl ⟨a,i⟩) l)=_ at e
      rw [loc_at] at e; simpa [rotor,neq,b] using e
    apply local_const (s.odd_len a).1 (by have := (s.odd_len a).2; omega) b _ i
    intro i j hj
    have e := loc_at s a i
    have t : (loc s a i).val=cm (s.len a) (rm i) := by
      have ee := Sum.inl.inj e
      simpa [Schedule.turn,Schedule.flip,shift,move] using (congrArg (fun z : Σ a, Fin (s.len a) => z.2.val) ee).symm
    exact (Fin.ext (hj.trans t.symm) : j=loc s a i) ▸ one_exception (loc s a) b (zero a) h i
  have sync (a : Fin v) (l : Lane k) : z (.inl ⟨a,zero a⟩,l)=x a := by
    let g (l : Lane k) := z (.inl ⟨a,zero a⟩,l)
    have next (l : Lane k) : g (finRotate _ l)=g l := by
      have e := fx (.inl ⟨a,zero a⟩,l)
      change z (s.turn (.inl ⟨a,zero a⟩),rotor s (fun _=>true) (.inl ⟨a,zero a⟩) l)=_ at e
      rw [loc_at] at e
      simp only [rotor,zero,true_and,ite_true] at e
      exact (const a _ _).symm.trans e
    obtain ⟨b,hb⟩ := Classes39.cap_sync g g (fun _ => rfl) (fun i => (next i).symm)
    exact (hb l).1.trans (hb 0).1.symm
  refine ⟨x,Equiv.ext fun i => ?_⟩
  rw [←congrFun val]
  rcases i with ⟨(⟨a,i⟩|g),l⟩
  · simp only [EvenPair37.successor,const a l i,sync]
    cases h : x a <;> simp [turn_at,T,Schedule.flip,shift,move,rotor,h]
  · cases h : z (.inr g,l) <;> simp [EvenPair37.successor,h,T,turn_at,Schedule.flip,shift,move,rotor]

theorem injective : Function.Injective (turn (k:=k) s) := by
  intro x y eq; apply s.distinct_flip
  apply Equiv.ext; intro a; exact congrArg Prod.fst (Equiv.congr_fun eq (a,0))

theorem supports (x : Fin v → Bool) (i : Cell s k) : turn s x i=i ∨ turn s x i=turn s (fun _=>true) i := by
  rcases i with ⟨(⟨a,i⟩|g),l⟩
  · cases h : x a <;> simp [turn_at,rotor,Schedule.flip,shift,move,h]
  · left; rfl
#print axioms decode
#print axioms sign_turn
end
end PermanentMod.Frame41.Lanes
