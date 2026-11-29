import Flatten

/-! Same-budget transfer for any number of gates and outputs when every
product introduces a fresh pair of independent input coordinates. The older
parts of the two operands can even be arbitrary Boolean functions. -/
namespace EightInputLifts.FreshPairs
open SevenInputLifts.Semantic

def lift (f : Fn n) : Fn (n+2) := fun x => f x.2.2
def slice (f : Fn (n+2)) : Fn n := fun x => f (false,false,x)
def zero (n : Nat) : Fn n := fun _ => false
def left (p : Fn n) : Fn (n+2) := fun x => x.1 ^^ p x.2.2
def right (q : Fn n) : Fn (n+2) := fun x => x.2.1 ^^ q x.2.2

private theorem const_aff (b : Bool) : Affine (fun _ : Cube n => b) := by intro u x; rfl
private theorem aff_quad {a : Fn n} (h : Affine a) : Quadratic a := by
  intro u
  rw [show delta u a = fun _ => delta u a (origin n) from funext (h u)]
  exact const_aff _
private theorem quad_add {a b : Fn n} (h : Quadratic a) (k : Quadratic b) :
    Quadratic (plus a b) := by
  intro u
  have swap (v w y z : Bool) : (v ^^ w ^^ (y ^^ z)) = ((v ^^ y) ^^ (w ^^ z)) := by decide +revert
  rw [show delta u (plus a b) = plus (delta u a) (delta u b) from funext (fun x => swap ..)]
  exact affine_plus (h u) (k u)
private theorem lift_aff {a : Fn n} (h : Affine a) : Affine (lift a) := by
  intro u x; exact h u.2.2 x.2.2
private theorem slice_aff {a : Fn (n+2)} (h : Affine a) : Affine (slice a) := by
  intro u x; exact h (false,false,u) (false,false,x)
private theorem slice_quad {a : Fn (n+2)} (h : Quadratic a) : Quadratic (slice a) := by
  intro u; exact slice_aff (h (false,false,u))
private theorem left_aff {p : Fn n} (h : Affine p) : Affine (left p) := by
  apply affine_plus (g := lift p) _ (lift_aff h)
  rintro ⟨u,_,_⟩ ⟨x,_,_⟩; cases u <;> cases x <;> rfl
private theorem right_aff {q : Fn n} (h : Affine q) : Affine (right q) := by
  apply affine_plus (g := lift q) _ (lift_aff h)
  rintro ⟨_,u,_⟩ ⟨_,x,_⟩; cases u <;> cases x <;> rfl

private theorem right_origin (x : Cube n) : shift n x (origin n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => rcases x with ⟨b,x⟩; simp [shift,origin,ih x]; rfl

def gated (f p q : Fn n) (c : Bool) : Fn (n+2) :=
  plus (lift f) (if c then prod (left p) (right q) else zero _)

/-- A quadratic readout using the newest product forces both older operand
parts to be affine. Removing that product leaves a quadratic readout. -/
theorem peel {f p q : Fn n} {c : Bool} (h : Quadratic (gated f p q c)) :
    Quadratic f ∧ (c = true → Affine p ∧ Affine q) := by
  cases c with
  | false =>
    have e : slice (gated f p q false) = f := by funext x; simp [slice,gated,lift,plus,zero]
    exact ⟨e ▸ slice_quad h, by intro eq; cases eq⟩
  | true =>
    have eqp : slice (delta (false,true,origin n) (gated f p q true)) = p := by
      funext x
      simp only [slice,delta,shift,right_origin,gated,ite_true,plus,lift,prod,left,right]
      cases f x <;> cases p x <;> cases q x <;> rfl
    have eqq : slice (delta (true,false,origin n) (gated f p q true)) = q := by
      funext x
      simp only [slice,delta,shift,right_origin,gated,ite_true,plus,lift,prod,left,right]
      cases f x <;> cases p x <;> cases q x <;> rfl
    have hp := eqp ▸ slice_aff (h (false,true,origin n))
    have hq := eqq ▸ slice_aff (h (true,false,origin n))
    have drop : plus (slice (gated f p q true)) (prod p q) = f := by
      funext x; simp [plus,slice,gated,lift,prod,left,right]
    exact ⟨drop ▸ quad_add (slice_quad h) (affine_product_quadratic hp hq), fun _ => ⟨hp,hq⟩⟩

inductive Bank : Nat → Type where
  | base (n : Nat) : Bank n
  | step {n} (old : Bank n) (p q : Fn n) : Bank (n+2)

def Bank.gates : {n : Nat} → Bank n → List (Fn n)
  | _, .base _ => []
  | _, .step b p q => prod (left p) (right q) :: b.gates.map lift

noncomputable def retained (p q : Fn n) : Fn (n+2) := by
  classical
  exact if Affine p ∧ Affine q then prod (left p) (right q) else zero _

noncomputable def Bank.flat : {n : Nat} → Bank n → List (Fn n)
  | _, .base _ => []
  | _, .step b p q => retained p q :: b.flat.map lift

private theorem weaken {a : Fn n} {ds : List (Fn n)} (h : Available ds f) :
    Available (a::ds) f := by
  induction h with
  | affine h => exact .affine h
  | gate h => exact .gate (List.mem_cons_of_mem _ h)
  | add _ _ ih jh => exact .add ih jh
private theorem lift_wire {ds : List (Fn n)} (h : Available ds f) :
    Available (ds.map lift) (lift f) := by
  induction h with
  | affine h => exact .affine (lift_aff h)
  | gate h => exact .gate (List.mem_map_of_mem h)
  | add _ _ ih jh => exact .add ih jh
private theorem lift_circuit {ds : List (Fn n)} (h : Circuit true ds) :
    Circuit true (ds.map lift) := by
  induction h with
  | empty => exact .empty
  | step _ a b hab ih =>
    exact .step ih (lift_wire a) (lift_wire b) (fun _ => ⟨lift_aff (hab rfl).1,lift_aff (hab rfl).2⟩)
private theorem flat_built (b : Bank n) : Circuit true b.flat := by
  induction b with
  | base => exact .empty
  | step b p q ih =>
    classical
    simp only [Bank.flat,retained]
    split
    · rename_i h
      have a := left_aff h.1
      have d := right_aff h.2
      exact .step (lift_circuit ih) (.affine a) (.affine d) (fun _ => ⟨a,d⟩)
    · exact Circuit.step (p := zero _) (q := zero _) (lift_circuit ih)
        (.affine (const_aff false)) (.affine (const_aff false))
        (fun _ => ⟨const_aff false,const_aff false⟩)

private theorem separate {old : List (Fn n)} {p q : Fn n} {f : Fn (n+2)}
    (h : Available (prod (left p) (right q) :: old.map lift) f) :
    ∃ a r c, Affine a ∧ Available old r ∧ f = plus a (gated r p q c) := by
  have az : Affine (zero n) := const_aff false
  induction h with
  | affine ha =>
    exact ⟨_,zero _,false,ha,.affine az,by funext x; simp [plus,gated,zero,lift]⟩
  | gate h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨zero _,zero _,true,const_aff false,.affine az,by funext x; simp [plus,gated,zero,lift]⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact ⟨zero _,r,false,const_aff false,.gate hr,by funext x; simp [plus,gated,zero]⟩
  | add _ _ ih jh =>
    obtain ⟨a,r,c,ha,hr,rfl⟩ := ih
    obtain ⟨b,s,d,hb,hs,rfl⟩ := jh
    refine ⟨plus a b,plus r s,c ^^ d,affine_plus ha hb,.add hr hs,?_⟩
    funext x
    have combine (a r b s w c d : Bool) :
        ((a ^^ (r ^^ (c && w))) ^^ (b ^^ (s ^^ (d && w)))) =
        ((a ^^ b) ^^ ((r ^^ s) ^^ ((c ^^ d) && w))) := by decide +revert
    have result := combine (a x) (r x.2.2) (b x) (s x.2.2) (prod (left p) (right q) x) c d
    cases c <;> cases d <;> simpa [plus,gated,lift,zero] using result


private theorem flat_readout (b : Bank n) {f : Fn n} (h : Available b.gates f)
    (hf : Quadratic f) : Available b.flat f := by
  induction b with
  | base => exact h
  | step b p q ih =>
    classical
    obtain ⟨a,r,c,ha,hr,e⟩ := separate h
    have drop : plus f a = gated r p q c := by rw [e]; funext x; simp [plus,Bool.xor_comm]
    obtain ⟨qr,pq⟩ := peel (drop ▸ quad_add hf (aff_quad ha))
    rw [e]; apply Available.add (.affine ha)
    apply Available.add (weaken (lift_wire (ih hr qr)))
    cases c with
    | false => exact .affine (const_aff false)
    | true =>
      have hg := pq rfl
      have eq : retained p q = prod (left p) (right q) := by simp [retained,hg]
      exact .gate (eq ▸ List.mem_cons_self)

/-- A single flat circuit of the original size supplies *all* the quadratic
readouts of an arbitrary fresh-pair history, even in the presence of high
intermediate functions and arbitrarily many output coordinates. -/
theorem transfer (b : Bank n) : Circuit true b.flat ∧ b.flat.length = b.gates.length ∧
    ∀ f, Available b.gates f → Quadratic f → Available b.flat f := by
  refine ⟨flat_built b,?_,fun _ h q => flat_readout b h q⟩
  induction b with
  | base => rfl
  | step b p q ih => simp [Bank.flat,Bank.gates,ih]

#print axioms peel
#print axioms transfer
end EightInputLifts.FreshPairs
