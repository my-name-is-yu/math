import Core.Schedule321Board
import Core.Principle

namespace QLineBoard

open Equiv Finset
open Classical

noncomputable section

variable {V : Type} (k : V → ℕ)

abbrev Token := (v : V) × Fin (k v + 1)
abbrev Cell := (Token k × Bool) ⊕ V

def base (x : V → Bool) : Perm (Token k) :=
  sigmaCongrRight fun v => if x v then finRotate _ else Equiv.refl _

def bridge (v : V) : Token k := ⟨v,0⟩

def owner : Cell k → V
  | .inl (t,_) => t.1
  | .inr v => v

def group : Cell k → Token k
  | .inl (t,_) => t
  | .inr v => bridge k v

def lane : Cell k → ℕ
  | .inl (_,false) => 1
  | .inl (_,true) => 2
  | .inr _ => 0

def straight (x : V → Bool) : Perm (Cell k) :=
  sumCongr (prodCongr (base k x) (Equiv.refl _)) (Equiv.refl _)

def twist (x : V → Bool) : Perm (Cell k) where
  toFun
    | .inl (⟨v,i⟩,b) => if i=0 ∧ x v=true then
        if b then .inr v else .inl (bridge k v,true)
      else .inl (⟨v,i⟩,b)
    | .inr v => if x v then .inl (bridge k v,false) else .inr v
  invFun
    | .inl (⟨v,i⟩,b) => if i=0 ∧ x v=true then
        if b then .inl (bridge k v,false) else .inr v
      else .inl (⟨v,i⟩,b)
    | .inr v => if x v then .inl (bridge k v,true) else .inr v
  left_inv := by
    rintro (⟨⟨v,i⟩,b⟩|v)
    · by_cases hi : i=0
      · subst i; cases h : x v <;> cases b <;> simp [bridge,h]
      · simp [hi]
    · cases h : x v <;> simp [h,bridge]
  right_inv := by
    rintro (⟨⟨v,i⟩,b⟩|v)
    · by_cases hi : i=0
      · subst i; cases h : x v <;> cases b <;> simp [bridge,h]
      · simp [hi]
    · cases h : x v <;> simp [h,bridge]

def run (x : V → Bool) : Perm (Cell k) := (straight k x).trans (twist k x)
abbrev step := run k (fun _ => true)

@[simp] theorem base_false (v : V) (i : Fin (k v+1)) :
    base k (fun _ => false) ⟨v,i⟩ = ⟨v,i⟩ := rfl

@[simp] theorem base_eval (x : V → Bool) (v : V) (i : Fin (k v+1)) :
    base k x ⟨v,i⟩ = ⟨v,if x v then finRotate _ i else i⟩ := by
  cases h : x v <;> simp [base,h]

@[simp] theorem straight_left (x : V → Bool) (t : Token k) (b : Bool) :
    straight k x (.inl (t,b)) = .inl (base k x t,b) := rfl

@[simp] theorem straight_right (x : V → Bool) (v : V) :
    straight k x (.inr v) = .inr v := rfl

@[simp] theorem group_twist (x : V → Bool) (c : Cell k) :
    group k (twist k x c) = group k c := by
  rcases c with ⟨⟨v,i⟩,b⟩|v
  · cases h : x v <;> by_cases hi : i=0 <;>
      simp_all [twist,bridge,group]; cases b <;> simp
  · cases h : x v <;> simp [h,twist,group]

theorem owner_run (x : V → Bool) (c : Cell k) : owner k (run k x c) = owner k c := by
  have same (c : Cell k) : (group k c).1 = owner k c := by cases c <;> rfl
  simp only [←same,run,Equiv.trans_apply,group_twist]
  rcases c with ⟨⟨v,i⟩,b⟩|v <;> simp [group]

theorem run_choice (x : V → Bool) (c : Cell k) :
    run k x c = if x (owner k c) then step k c else c := by
  rcases c with ⟨⟨v,i⟩,b⟩|v <;> cases h : x v <;>
    simp [run,owner,h,twist]

@[simp] theorem step_extra (v : V) : step k (.inr v) = .inl (bridge k v,false) := rfl

theorem step_nonterminal (v : V) (i : Fin (k v)) (b : Bool) :
    step k (.inl (⟨v,i.castSucc⟩,b)) = .inl (⟨v,i.succ⟩,b) := by
  have nz : (i.succ : Fin (k v+1)) ≠ 0 := by simp
  simp [run,twist,nz]

@[simp] theorem step_terminal_false (v : V) :
    step k (.inl (⟨v,Fin.last (k v)⟩,false)) = .inl (bridge k v,true) := by
  simp [run,twist]

@[simp] theorem step_terminal_true (v : V) :
    step k (.inl (⟨v,Fin.last (k v)⟩,true)) = .inr v := by
  simp [run,twist]

theorem step_ne (c : Cell k) : step k c ≠ c := by
  rcases c with ⟨⟨v,i⟩,b⟩|v
  · induction i using Fin.lastCases with
    | last => cases b <;> simp
    | cast i =>
      rw [step_nonterminal]
      intro h
      have h' : i.succ = i.castSucc := by simpa using h
      have := congrArg Fin.val h'
      simp at this
  · simp

def Supported := {p : Perm (Cell k) // ∀ c, p c=c ∨ p c=step k c}

theorem supported_run (x : V → Bool) (c : Cell k) :
    run k x c=c ∨ run k x c=step k c := by
  rw [run_choice]
  split <;> simp

private theorem moved_iff (p : Supported k) (c : Cell k) :
    p.val c ≠ c ↔ p.val (step k c) ≠ step k c := by
  constructor
  · intro h eq
    exact step_ne k c (p.val.injective (eq.trans ((p.property c).resolve_left h).symm))
  · intro h eq
    obtain ⟨a,ha⟩ := p.val.surjective (step k c)
    rcases p.property a with stay|mov
    · have eq' := stay.symm.trans ha
      exact h (eq' ▸ stay)
    · have eq' := (step k).injective (mov.symm.trans ha)
      subst a
      exact step_ne k c (ha.symm.trans eq)

private theorem moved_twin (p : Supported k) (v : V) (i : Fin (k v+1)) (b : Bool) :
    p.val (.inl (⟨v,i⟩,b)) ≠ .inl (⟨v,i⟩,b) ↔ p.val (.inr v) ≠ .inr v := by
  have along (j : Fin (k v+1)) (b : Bool) :
      p.val (.inl (⟨v,j⟩,b)) ≠ .inl (⟨v,j⟩,b) ↔
      p.val (.inl (bridge k v,b)) ≠ .inl (bridge k v,b) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := moved_iff k p (.inl (⟨v,j.castSucc⟩,b))
      rw [step_nonterminal] at h
      exact h.symm.trans ih
  have h := moved_iff k p (.inr v)
  rw [step_extra] at h
  cases b
  · exact (along i false).trans h.symm
  · have last := moved_iff k p (.inl (⟨v,Fin.last (k v)⟩,true))
    rw [step_terminal_true] at last
    exact (along i true).trans (((along _ true).symm).trans last)

def decode (p : Supported k) (v : V) : Bool := decide (p.val (.inr v) ≠ .inr v)

theorem decode_eq (p : Supported k) (c : Cell k) :
    decode k p (owner k c) = true ↔ p.val c ≠ c := by
  have h (v : V) : decode k p v = true ↔ p.val (.inr v) ≠ .inr v := by
    unfold decode
    exact Bool.decide_iff _
  rcases c with ⟨⟨v,i⟩,b⟩|v
  · exact (h v).trans (moved_twin k p v i b).symm
  · exact h v

def matching : (V → Bool) ≃ Supported k where
  toFun x := ⟨run k x,supported_run k x⟩
  invFun := decode k
  left_inv x := by
    funext v
    change decide (run k x (.inr v) ≠ .inr v) = x v
    rw [run_choice]
    cases h : x v <;> simp [owner,h]
  right_inv p := by
    apply Subtype.ext
    ext c
    change run k (decode k p) c = p.val c
    rw [run_choice]
    by_cases h : p.val c=c
    · exact (if_neg (mt (decode_eq k p c).mp (Classical.not_not.mpr h))).trans h.symm
    · exact (if_pos ((decode_eq k p c).mpr h)).trans ((p.property c).resolve_left h).symm

end
end QLineBoard
