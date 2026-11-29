import Std

/-! Gate elimination for appending a private product to any nonzero output column.
Coefficient syntax includes arbitrary XORs and constants. An AND extends the pool
of variables by one. No degree restriction is placed on its arguments. -/
namespace PrivatePair

inductive Lin (X : Type) where
  | lit (b : Bool)
  | var (x : X)
  | add (a b : Lin X)

def Lin.eval (s : X → Bool) : Lin X → Bool
  | .lit b => b
  | .var x => s x
  | .add a b => a.eval s ^^ b.eval s

def Lin.sub (s : X → Lin Z) : Lin X → Lin Z
  | .lit b => .lit b
  | .var x => s x
  | .add a b => .add (a.sub s) (b.sub s)

theorem Lin.eval_sub (a : Lin X) (r : X → Lin Z) (s : Z → Bool) :
    (a.sub r).eval s = a.eval (fun x => (r x).eval s) := by
  induction a <;> simp [Lin.sub,Lin.eval, *]

def put (a : B) (s : X → B) : Option X → B
  | none => a
  | some x => s x

inductive Prog (I : Type) : Type → Type 1 where
  | done {X : Type} (o : I → Lin X) : Prog I X
  | gate {X : Type} (a b : Lin X) (tail : Prog I (Option X)) : Prog I X

def Prog.eval : Prog I X → (X → Bool) → I → Bool
  | .done o, s => fun i => (o i).eval s
  | .gate a b t,s => t.eval (put (a.eval s && b.eval s) s)

def Prog.size : Prog I X → Nat
  | .done _ => 0
  | .gate _ _ t => t.size+1

def up (r : X → Lin Z) : Option X → Lin (Option Z) :=
  put (.var none) (fun x => (r x).sub (fun z => .var (some z)))

def Prog.sub : Prog I X → (X → Lin Z) → Prog I Z
  | .done o,r => .done (fun i => (o i).sub r)
  | .gate a b t,r => .gate (a.sub r) (b.sub r) (t.sub (up r))

theorem Prog.size_sub (p : Prog I X) (r : X → Lin Z) : (p.sub r).size = p.size := by
  induction p generalizing Z <;> simp [Prog.sub,Prog.size, *]

theorem Prog.eval_sub (p : Prog I X) (r : X → Lin Z) (s : Z → Bool) :
    (p.sub r).eval s = p.eval (fun x => (r x).eval s) := by
  induction p generalizing Z with
  | done => funext i; exact Lin.eval_sub ..
  | gate a b t ih =>
    simp only [Prog.sub,Prog.eval,ih,Lin.eval_sub]
    apply congrArg t.eval
    funext x
    cases x <;> simp [up,put,Lin.eval,Lin.eval_sub]

def Lin.slope (c : X → Bool) : Lin X → Bool
  | .lit _ => false
  | .var x => c x
  | .add a b => a.slope c ^^ b.slope c

def shift (s c : X → Bool) (g : Bool) (x : X) := s x ^^ (g && c x)

@[simp] theorem shift_false (s c : X → Bool) : shift s c false = s := by
  funext x; simp [shift]

theorem Lin.eval_shift (a : Lin X) (s c : X → Bool) (g : Bool) :
    a.eval (shift s c g) = (a.eval s ^^ (g && a.slope c)) := by
  induction a with
  | lit b => simp [Lin.eval,Lin.slope]
  | var => rfl
  | add a b ih jh =>
    simp only [Lin.eval,Lin.slope,ih,jh]
    generalize a.eval s = w, b.eval s = x, a.slope c = y, b.slope c = z
    cases g <;> cases w <;> cases x <;> cases y <;> cases z <;> decide

def exprShift (r : X → Lin Z) (c : X → Bool) (d : Lin Z) (x : X) : Lin Z :=
  if c x then .add (r x) d else r x

theorem eval_exprShift (s : Z → Bool) (r : X → Lin Z) (c : X → Bool) (d : Lin Z) :
    (fun x => (exprShift r c d x).eval s) = shift (fun x => (r x).eval s) c (d.eval s) := by
  funext x
  cases h : c x <;> simp [exprShift,h,shift,Lin.eval]

private theorem kill {a b : Lin X} (t : Prog I (Option X)) (r : X → Lin Z) (c : X → Bool)
    (sel : Lin X) (used : sel.slope c = true) (operand : sel = a ∨ sel = b) :
    ∃ q : Prog I Z, q.size < (Prog.gate a b t).size ∧
      ∀ s, ∃ g, q.eval s = (Prog.gate a b t).eval (shift (fun x => (r x).eval s) c g) := by
  let d := sel.sub r
  let m : Option X → Lin Z := put (.lit false) (exprShift r c d)
  refine ⟨t.sub m,by simp [Prog.size_sub,Prog.size],?_⟩
  intro s
  let z := shift (fun x => (r x).eval s) c (d.eval s)
  refine ⟨d.eval s,?_⟩
  have vanish : sel.eval z = false := by simp [z,Lin.eval_shift,used,d,Lin.eval_sub]
  have prodZero : (a.eval z && b.eval z) = false := by
    rcases operand with rfl | rfl <;> simp [vanish]
  rw [Prog.eval_sub]
  change t.eval _ = t.eval (put (a.eval z && b.eval z) z)
  rw [prodZero]
  apply congrArg t.eval
  funext k
  cases k with
  | none => rfl
  | some x => exact congrFun (eval_exprShift s r c d) x

/-- Either some directional use at an AND can be eliminated, or the derivative
of every readout along this direction is constant on every assignment. -/
theorem eliminate_or_constant (p : Prog I X) (r : X → Lin Z) (c : X → Bool) :
    (∃ q : Prog I Z, q.size < p.size ∧
      ∀ s, ∃ g, q.eval s = p.eval (shift (fun x => (r x).eval s) c g)) ∨
    (∃ v : I → Bool, ∀ s g i,
      p.eval (shift (fun x => (r x).eval s) c g) i =
      (p.eval (fun x => (r x).eval s) i ^^ (g && v i))) := by
  induction p generalizing Z with
  | done o =>
    exact Or.inr ⟨fun i => (o i).slope c, fun s g i => Lin.eval_shift ..⟩
  | @gate X a b t ih =>
    by_cases ha : a.slope c = true
    · exact Or.inl (kill t r c a ha (Or.inl rfl))
    by_cases hb : b.slope c = true
    · exact Or.inl (kill t r c b hb (Or.inr rfl))
    let l := a.sub r
    let m := b.sub r
    let next (s : Z → Bool) := put (l.eval s && m.eval s) s
    let orig (s : Z → Bool) := fun x => (r x).eval s
    let val (s : Z → Bool) := fun j => (up r j).eval (next s)
    have tailState (s : Z → Bool) (g : Bool) :
        put (a.eval (shift (orig s) c g) && b.eval (shift (orig s) c g)) (shift (orig s) c g) =
          shift (val s) (put false c) g := by
      funext j
      cases j with
      | none => simp [Lin.eval_shift,ha,hb,put,shift,val,next,up,l,m,orig,Lin.eval,Lin.eval_sub]
      | some x => simp [orig,val,shift,put,up,Lin.eval_sub,Lin.eval,next]
    have tailBase (s : Z → Bool) :
        put (a.eval (orig s) && b.eval (orig s)) (orig s) = val s := by
      simpa [shift] using tailState s false
    rcases ih (up r) (put false c) with ⟨q,hq,sim⟩ | ⟨v,hv⟩
    · left
      refine ⟨.gate l m q,by simp only [Prog.size]; omega,?_⟩
      intro s
      obtain ⟨g,hg⟩ := sim (next s)
      refine ⟨g,?_⟩
      change q.eval (next s) = t.eval _
      rw [tailState]
      exact hg
    · right
      refine ⟨v,?_⟩
      intro s g i
      change t.eval _ i = (t.eval _ i ^^ (g && v i))
      rw [tailState,tailBase]
      exact hv (next s) g i

/-- If a circuit computes F(x) XOR v*(g AND h) for a nonzero column v, a strictly
shorter unrestricted XOR-AND circuit computes F on the old inputs. -/
theorem private_pair_lower (p : Prog I (Option (Option X))) (f : (X → Bool) → I → Bool)
    (v : I → Bool) (hv : ∃ i, v i = true)
    (hp : ∀ x g h i, p.eval (put g (put h x)) i = (f x i ^^ (v i && (g && h)))) :
    ∃ q : Prog I X, q.size < p.size ∧ ∀ x, q.eval x = f x := by
  let r : Option (Option X) → Lin (Option X) := put (.lit false) (fun j => .var j)
  let c : Option (Option X) → Bool := put true (fun _ => false)
  have sep (s : Option X → Bool) (g : Bool) :
      shift (fun j => (r j).eval s) c g = put g s := by
    funext j; cases j <;> simp [shift,r,c,put,Lin.eval]
  have base (s : Option X → Bool) : (fun j => (r j).eval s) = put false s := by
    simpa [shift] using sep s false
  rcases eliminate_or_constant p r c with ⟨q,hq,sim⟩ | ⟨col,hcol⟩
  · let h0 : Option X → Lin X := put (.lit false) (fun x => .var x)
    refine ⟨q.sub h0,by simpa [Prog.size_sub] using hq,?_⟩
    intro x
    obtain ⟨g,hg⟩ := sim (put false x)
    rw [sep] at hg
    have hr : (fun j => (h0 j).eval x) = put false x := by funext j; cases j <;> rfl
    rw [Prog.eval_sub,hr,hg]
    funext i; simp [hp]
  · obtain ⟨i,hi⟩ := hv
    let x : X → Bool := fun _ => false
    have ez := hcol (put false x) true i
    have eo := hcol (put true x) true i
    rw [sep,base,hp,hp] at ez eo
    cases fx : f x i <;> cases cc : col i <;> simp [hi,fx,cc] at ez eo

def Prog.addOut : Prog I X → (I → Lin X) → Prog I X
  | .done o,r => .done (fun i => .add (o i) (r i))
  | .gate a b t,r => .gate a b (t.addOut (fun i => (r i).sub (fun x => .var (some x))))

theorem Prog.size_addOut (p : Prog I X) (r : I → Lin X) : (p.addOut r).size = p.size := by
  induction p <;> simp [Prog.addOut,Prog.size, *]

theorem Prog.eval_addOut (p : Prog I X) (r : I → Lin X) (s : X → Bool) (i : I) :
    (p.addOut r).eval s i = (p.eval s i ^^ (r i).eval s) := by
  induction p with
  | done => rfl
  | gate a b t ih => simp [Prog.addOut,Prog.eval,ih,Lin.eval_sub,Lin.eval,put]

/-- One additional AND supplies the same private product to every selected readout. -/
theorem private_pair_upper (p : Prog I X) (v : I → Bool) :
    ∃ q : Prog I (Option (Option X)), q.size = p.size + 1 ∧
      ∀ x g h i, q.eval (put g (put h x)) i = (p.eval x i ^^ (v i && (g && h))) := by
  let embed (x : X) : Lin (Option (Option (Option X))) := .var (some (some (some x)))
  let corr (i : I) : Lin (Option (Option (Option X))) := if v i then .var none else .lit false
  refine ⟨.gate (.var none) (.var (some none)) ((p.sub embed).addOut corr),?_,?_⟩
  · simp [Prog.size,Prog.size_addOut,Prog.size_sub]
  · intro x g h i
    cases e : v i <;> simp [Prog.eval,Prog.eval_addOut,Prog.eval_sub,Lin.eval,put,embed,corr,e]

#print axioms private_pair_lower
#print axioms private_pair_upper
end PrivatePair
