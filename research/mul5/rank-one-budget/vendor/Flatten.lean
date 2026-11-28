import Std

/-! Semantic quadratic circuits and one layer of affine products, on a finite
Boolean cube of arbitrary dimension. XOR and affine constants are free. -/
namespace SevenInputLifts.Semantic

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def origin : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false, origin n)

def shift : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (a,x), (b,y) => (a ^^ b, shift n x y)

theorem shift_origin (n : Nat) (v : Cube n) : shift n (origin n) v = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih => rcases v with ⟨b,v⟩; simp only [shift,origin, Bool.false_xor, ih]; rfl

def total : (n : Nat) → (Cube n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

private theorem total_add (n : Nat) (f g : Cube n → Nat) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_one (n : Nat) : total n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih,Nat.pow_succ,Nat.mul_two]

private theorem total_shift (n : Nat) (v : Cube n) (f : Cube n → Nat) :
    total n (fun x => f (shift n x v)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨b,v⟩
    have h0 := ih v (fun x => f (false,x))
    have h1 := ih v (fun x => f (true,x))
    cases b <;> simp only [total,shift,Bool.xor_false,Bool.false_xor,Bool.true_xor,
      Bool.not_true] <;> omega

private theorem total_mono (n : Nat) (f g : Cube n → Nat) (h : ∀ x, f x ≤ g x) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Nat.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

private theorem tight (n : Nat) (f g : Cube n → Nat) (h : ∀ x, f x ≤ g x)
    (ht : total n g ≤ total n f) : ∀ x, f x = g x := by
  induction n with
  | zero => intro x; cases x; exact Nat.le_antisymm (h ()) ht
  | succ n ih =>
    have h₀ := total_mono n _ _ (fun x => h (false,x))
    have h₁ := total_mono n _ _ (fun x => h (true,x))
    simp only [total] at ht
    rintro ⟨b,x⟩
    cases b
    · exact ih _ _ (fun x => h (false,x)) (by omega) x
    · exact ih _ _ (fun x => h (true,x)) (by omega) x

abbrev Fn (n : Nat) := Cube n → Bool
def delta {n} (u : Cube n) (f : Fn n) : Fn n := fun x => f (shift n x u) ^^ f x
def Affine {n} (f : Fn n) := ∀ u x, delta u f x = delta u f (origin n)
def Quadratic {n} (f : Fn n) := ∀ u, Affine (delta u f)
def plus {n} (f g : Fn n) : Fn n := fun x => f x ^^ g x
def prod {n} (f g : Fn n) : Fn n := fun x => f x && g x
def wt {n} (f : Fn n) := total n (fun x => (f x).toNat)

private theorem affine_const {n} (b : Bool) : Affine (fun _ : Cube n => b) := by
  intro u x; rfl

private theorem xor_swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

private theorem xor_cancel (a b : Bool) : a = ((a ^^ b) ^^ b) := by decide +revert

private theorem delta_plus {n} (u : Cube n) (f g : Fn n) :
    delta u (plus f g) = plus (delta u f) (delta u g) := by
  funext x; exact xor_swap _ _ _ _

theorem affine_plus {n} {f g : Fn n} (hf : Affine f) (hg : Affine g) :
    Affine (plus f g) := by
  intro u x; rw [delta_plus]; simp only [plus,hf u x,hg u x]

private theorem affine_quadratic {n} {f : Fn n} (h : Affine f) : Quadratic f := by
  intro u
  rw [show delta u f = (fun _ => delta u f (origin n)) from funext (h u)]
  exact affine_const _

private theorem quadratic_plus {n} {f g : Fn n} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (plus f g) := by
  intro u; rw [delta_plus]; exact affine_plus (hf u) (hg u)

private theorem product_difference (a b u v : Bool) :
    (((a ^^ u) && (b ^^ v)) ^^ (a && b)) =
      (((a && v) ^^ (b && u)) ^^ (u && v)) := by decide +revert

/-- A product of affine truth functions has affine first differences, the
quadratic predicate used by the semantic circuit theorem. -/
theorem affine_product_quadratic {n} {p q : Fn n} (hp : Affine p) (hq : Affine q) :
    Quadratic (prod p q) := by
  intro u
  let a := delta u p (origin n)
  let b := delta u q (origin n)
  have ep (x) : p (shift n x u) = (p x ^^ a) := by
    have e := hp u x; change (p (shift n x u) ^^ p x) = a at e
    rw [← e]; cases p x <;> cases p (shift n x u) <;> rfl
  have eq' (x) : q (shift n x u) = (q x ^^ b) := by
    have e := hq u x; change (q (shift n x u) ^^ q x) = b at e
    rw [← e]; cases q x <;> cases q (shift n x u) <;> rfl
  have e : delta u (prod p q) = plus (plus (if b then p else fun _ => false)
      (if a then q else fun _ => false)) (fun _ => a && b) := by
    funext x; simp only [delta,prod,ep,eq',product_difference,plus]
    cases a <;> cases b <;> simp
  rw [e]
  apply affine_plus
  · apply affine_plus
    · cases b <;> first | exact hp | exact affine_const _
    · cases a <;> first | exact hq | exact affine_const _
  · exact affine_const _

private theorem odd_count (a b c d : Bool) (h : ((d ^^ c) ^^ (b ^^ a)) = true) :
    1 ≤ a.toNat + b.toNat + c.toNat + d.toNat := by decide +revert

private theorem singleton_corner (a b c d : Bool)
    (h : a.toNat + b.toNat + c.toNat + d.toNat = 1) :
    a = ((b ^^ a) && (c ^^ a)) := by decide +revert

/-- A quadratic with support at most a quarter of the cube is one affine
product. The four points in a direction pair of nonzero second derivative
contain exactly one support point, and the two first derivatives are factors. -/
theorem small_support_product {n} (f : Fn n) (hq : Quadratic f) (hw : 4 * wt f ≤ 2^n) :
    ∃ l r : Fn n, Affine l ∧ Affine r ∧ f = prod l r := by
  classical
  by_cases ha : Affine f
  · exact ⟨f,fun _ => true,ha,affine_const _,by funext x; simp [prod]⟩
  have hex : ∃ u v, delta u f v ≠ delta u f (origin n) := by
    apply Classical.byContradiction
    intro h
    exact ha (fun u v => Classical.byContradiction (fun ne => h ⟨u,v,ne⟩))
  obtain ⟨u,v,hv⟩ := hex
  have hn : delta v (delta u f) (origin n) = true := by
    simp only [delta,shift_origin] at hv ⊢
    revert hv; generalize f (shift n v u) = a; generalize f v = b
    generalize f u = c; generalize f (origin n) = d
    decide +revert
  let corners := fun x => (f x).toNat + (f (shift n x u)).toNat +
    (f (shift n x v)).toNat + (f (shift n (shift n x v) u)).toNat
  have hodd (x) : 1 ≤ corners x := by
    apply odd_count
    exact (hq u v x).trans hn
  have hsum : total n corners = 4 * wt f := by
    have h1 := total_shift n u (fun x => (f x).toNat)
    have h2 := total_shift n v (fun x => (f x).toNat)
    have h3 := total_shift n v (fun x => (f (shift n x u)).toNat)
    simp only [corners,total_add,wt]
    omega
  have he := tight n (fun _ => 1) corners hodd (by rw [hsum,total_one]; exact hw)
  exact ⟨delta u f,delta v f,hq u,hq v,funext (fun x => singleton_corner _ _ _ _ (he x).symm)⟩

def fiber {n} (p q : Fn n) (a b : Bool) : Fn n :=
  fun x => (p x ^^ a) && (q x ^^ b)

private theorem partition (p q : Bool) :
    ((p ^^ false) && (q ^^ false)).toNat + ((p ^^ false) && (q ^^ true)).toNat +
    ((p ^^ true) && (q ^^ false)).toNat + ((p ^^ true) && (q ^^ true)).toNat = 1 := by
  decide +revert

private theorem light_fiber {n} (p q : Fn n) : ∃ a b, 4 * wt (fiber p q a b) ≤ 2^n := by
  have e := congrArg (total n) (funext (fun x => partition (p x) (q x)))
  simp only [total_add,total_one] at e
  by_cases h : 4 * wt (fiber p q false false) ≤ 2^n
  · exact ⟨false,false,h⟩
  by_cases h' : 4 * wt (fiber p q false true) ≤ 2^n
  · exact ⟨false,true,h'⟩
  by_cases h'' : 4 * wt (fiber p q true false) ≤ 2^n
  · exact ⟨true,false,h''⟩
  refine ⟨true,true,?_⟩
  simp only [wt,fiber] at h h' h'' ⊢
  omega

def correction {n} (p q : Fn n) (a b : Bool) : Fn n :=
  plus (if a then q else fun _ => false)
    (plus (if b then p else fun _ => false) (fun _ => a && b))

private theorem fiber_eq {n} (p q : Fn n) (a b : Bool) :
    fiber p q a b = plus (prod p q) (correction p q a b) := by
  funext x; cases a <;> cases b <;> simp only [fiber,plus,correction,prod,ite_true]
  all_goals cases p x <;> cases q x <;> rfl

private theorem quad_correction {n} {p q : Fn n} (hp : Quadratic p) (hq : Quadratic q)
    (a b : Bool) : Quadratic (correction p q a b) := by
  apply quadratic_plus
  · cases a <;> first | exact hq | exact affine_quadratic (affine_const _)
  · apply quadratic_plus
    · cases b <;> first | exact hp | exact affine_quadratic (affine_const _)
    · exact affine_quadratic (affine_const _)

inductive Available {n} (gates : List (Fn n)) : Fn n → Prop where
  | affine {f} (hf : Affine f) : Available gates f
  | gate {f} (hf : f ∈ gates) : Available gates f
  | add {f g} : Available gates f → Available gates g → Available gates (plus f g)

private theorem substitute {n} {old new : List (Fn n)}
    (h : ∀ g ∈ old, Available new g) {f} (hf : Available old f) : Available new f := by
  induction hf with
  | affine h => exact .affine h
  | gate hg => exact h _ hg
  | add _ _ ih jh => exact .add ih jh

private theorem quadratic_wire {n} {old : List (Fn n)} (h : ∀ g ∈ old, Quadratic g)
    {f} (hf : Available old f) : Quadratic f := by
  induction hf with
  | affine ha => exact affine_quadratic ha
  | gate hg => exact h _ hg
  | add _ _ ih jh => exact quadratic_plus ih jh

private theorem available_correction {n} {old : List (Fn n)} {p q : Fn n}
    (hp : Available old p) (hq : Available old q) (a b : Bool) :
    Available old (correction p q a b) := by
  apply Available.add
  · cases a <;> first | exact hq | exact .affine (affine_const _)
  · apply Available.add
    · cases b <;> first | exact hp | exact .affine (affine_const _)
    · exact .affine (affine_const _)

-- Gates are stored in reverse chronological order; factors may depend on
-- arbitrary linear combinations of all earlier gates and affine inputs.
inductive Circuit {n} (flat : Bool) : List (Fn n) → Prop where
  | empty : Circuit flat []
  | step {old p q} : Circuit flat old → Available old p → Available old q →
      (flat = true → Affine p ∧ Affine q) → Circuit flat (prod p q :: old)

/-- Every quadratic-wire realization has a same-size affine-product realization
containing all its output wires. This includes gate reuse, affine constants,
and arbitrary output XORs. -/
theorem flatten {n} {gates : List (Fn n)} (built : Circuit false gates)
    (quad : ∀ g ∈ gates, Quadratic g) :
    ∃ flat, Circuit true flat ∧ flat.length = gates.length ∧
      ∀ f, Available gates f → Available flat f := by
  induction built with
  | empty => exact ⟨[], .empty, rfl, fun _ h => h⟩
  | @step old p q prev hp hq _ ih =>
    have hprefix : ∀ g ∈ old, Quadratic g := fun g h => quad g (List.mem_cons_of_mem _ h)
    obtain ⟨out,hout,hlen,hwires⟩ := ih hprefix
    obtain ⟨a,b,hw⟩ := light_fiber p q
    have hc := quad_correction (quadratic_wire hprefix hp) (quadratic_wire hprefix hq) a b
    have hg := quad _ List.mem_cons_self
    have hquad : Quadratic (fiber p q a b) := by
      rw [fiber_eq]; exact quadratic_plus hg hc
    obtain ⟨l,r,hl,hr,hprod⟩ := small_support_product _ hquad hw
    let new := prod l r :: out
    have inc {f} (h : Available old f) : Available new f :=
      substitute (fun _ hg => Available.gate (List.mem_cons_of_mem _ hg)) (hwires _ h)
    have hcor := available_correction hp hq a b
    have heq : prod p q = plus (prod l r) (correction p q a b) := by
      rw [← hprod, fiber_eq]
      funext x; exact xor_cancel _ _
    refine ⟨new,.step hout (.affine hl) (.affine hr) (fun _ => ⟨hl,hr⟩),by simp [new,hlen],?_⟩
    intro f hf
    apply substitute (old := prod p q :: old) (new := new) _ hf
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · rw [h,heq]
      exact .add (.gate List.mem_cons_self) (inc hcor)
    · exact inc (.gate h)

/-- A lower certificate excluding all flat realizations of budget k also
excludes every semantic quadratic circuit of that budget for the same map. -/
theorem lower_to_quadratic {n} {I : Type} (outputs : I → Fn n) (k : Nat)
    (lower : ∀ gs : List (Fn n), Circuit true gs → gs.length ≤ k →
      ¬ (∀ i, Available gs (outputs i))) (gs : List (Fn n)) (built : Circuit false gs)
    (size : gs.length ≤ k) (quad : ∀ g ∈ gs, Quadratic g) :
    ¬ (∀ i, Available gs (outputs i)) := by
  intro computes
  obtain ⟨flat,hflat,hlen,hwire⟩ := flatten built quad
  exact lower flat hflat (hlen ▸ size) (fun i => hwire _ (computes i))

#print axioms affine_product_quadratic
#print axioms small_support_product
#print axioms flatten
#print axioms lower_to_quadratic

end SevenInputLifts.Semantic
