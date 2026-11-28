import Flatten

/-! A budget for affine products obtained from the absolute weight of a
quadratic Boolean function. This is the usual quadratic weight gap in a form
that supplies physical flat circuits in the semantic model. -/
namespace EightInputLifts.WeightBudget
open SevenInputLifts.Semantic

private theorem sum_add (n : Nat) (f g : Cube n → Nat) :
    total n (fun x => f x+g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; rw [ih,ih]; omega

private theorem sum_one (n : Nat) : total n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih,Nat.pow_succ]; omega

private theorem sum_shift (n : Nat) (u : Cube n) (f : Cube n → Nat) :
    total n (fun x => f (shift n x u)) = total n f := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    rcases u with ⟨b,u⟩
    have l := ih u (fun x => f (false,x))
    have r := ih u (fun x => f (true,x))
    cases b <;> simp only [total,shift,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] <;> omega

private theorem corners (a b c d : Bool) (h : ((d ^^ c) ^^ (b ^^ a)) = true) :
    a.toNat+b.toNat+c.toNat+d.toNat =
      1 + (a ^^ ((b ^^ a) && (c ^^ a))).toNat + (a ^^ ((b ^^ a) && (c ^^ a))).toNat := by
  decide +revert

private theorem quad_add {f g : Fn n} (hf : Quadratic f) (hg : Quadratic g) : Quadratic (plus f g) := by
  intro u
  have sh (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert
  rw [show delta u (plus f g) = plus (delta u f) (delta u g) from funext fun x => sh ..]
  exact affine_plus (hf u) (hg u)

/-- Remove one explicit affine product. The residual is quadratic and its
weight is determined exactly, including the equality cases of the weight gap. -/
theorem remove_pair (f : Fn n) (hf : Quadratic f) (hn : ¬ Affine f) :
    ∃ a b r : Fn n, Affine a ∧ Affine b ∧ Quadratic r ∧
      f = plus r (prod a b) ∧ 4 * wt f = 2^n + 2 * wt r := by
  classical
  have hex : ∃ u v, delta u f v ≠ delta u f (origin n) := by
    apply Classical.byContradiction
    intro h
    exact hn (fun u v => Classical.byContradiction (fun e => h ⟨u,v,e⟩))
  obtain ⟨u,v,hu⟩ := hex
  have odd : delta v (delta u f) (origin n) = true := by
    simp only [delta,shift_origin] at hu ⊢
    revert hu
    generalize f (shift n v u) = a
    generalize f v = b
    generalize f u = c
    generalize f (origin n) = d
    decide +revert
  let r := plus f (prod (delta u f) (delta v f))
  refine ⟨delta u f,delta v f,r,hf u,hf v,
    quad_add hf (affine_product_quadratic (hf u) (hf v)),?_,?_⟩
  · funext x; simp [r,plus]
  · have point (x : Cube n) :=
      corners (f x) (f (shift n x u)) (f (shift n x v)) (f (shift n (shift n x v) u))
        ((hf u v x).trans odd)
    have eq := congrArg (total n) (funext point)
    change total n (fun x => (((f x).toNat+(f (shift n x u)).toNat)+(f (shift n x v)).toNat)+
      (f (shift n (shift n x v) u)).toNat) = total n (fun x => (1+(r x).toNat)+(r x).toNat) at eq
    simp only [sum_add,sum_one] at eq
    have h1 := sum_shift n u (fun x => (f x).toNat)
    have h2 := sum_shift n v (fun x => (f x).toNat)
    have h3 := sum_shift n v (fun x => (f (shift n x u)).toNat)
    change 4 * total n (fun x => (f x).toNat) = 2^n + 2*total n (fun x => (r x).toNat)
    omega

def Realizable (s : Nat) (f : Fn n) :=
  ∃ ds : List (Fn n), Circuit true ds ∧ ds.length ≤ s ∧ Available ds f

private theorem aff_ok (s : Nat) {f : Fn n} (h : Affine f) : Realizable s f :=
  ⟨[],.empty,Nat.zero_le s,.affine h⟩

private theorem add_product {a b r : Fn n} (ha : Affine a) (hb : Affine b)
    (h : Realizable s r) : Realizable (s+1) (plus r (prod a b)) := by
  obtain ⟨ds,hd,len,hr⟩ := h
  refine ⟨prod a b :: ds,.step hd (.affine ha) (.affine hb) (fun _ => ⟨ha,hb⟩),by simp; omega,?_⟩
  apply Available.add _ (.gate List.mem_cons_self)
  induction hr with
  | affine h => exact .affine h
  | gate h => exact .gate (List.mem_cons_of_mem _ h)
  | add _ _ ih jh => exact .add ih jh

/-- A quadratic of weight at most (1−2⁻ˢ)/2 of the cube has a flat circuit
of at most s gates. The statement uses integer counts and allows free affine
readouts. In particular weight at most 3/8 costs at most two products. -/
theorem flat_of_weight (s : Nat) {f : Fn n} (hq : Quadratic f)
    (hw : 2^(s+1)*wt f + 2^n ≤ 2^s*2^n) : Realizable s f := by
  induction s generalizing f with
  | zero =>
    by_cases h : Affine f
    · exact aff_ok 0 h
    · obtain ⟨a,b,r,_,_,_,_,eq⟩ := remove_pair f hq h
      have pos := Nat.two_pow_pos n
      simp only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,Nat.one_mul] at hw
      omega
  | succ s ih =>
    by_cases h : Affine f
    · exact aff_ok _ h
    · obtain ⟨a,b,r,ha,hb,hr,eq,w⟩ := remove_pair f hq h
      rw [eq]
      apply add_product ha hb (ih hr ?_)
      have scaled := congrArg (fun v => 2^s*v) w
      simp only [Nat.mul_add,←Nat.mul_assoc] at scaled
      rw [Nat.pow_succ] at hw
      rw [Nat.pow_succ] at hw
      simp only [Nat.pow_succ]
      have factor (t : Nat) : t*2*2 = t*4 := by omega
      rw [factor] at hw
      have rhs (a b : Nat) : a*2*b = a*b + a*b := by
        rw [Nat.mul_comm a 2,Nat.mul_assoc]; omega
      rw [rhs] at hw
      omega

/-- The strict threshold in the four-fiber argument gives a single product
with free affine corrections, in every dimension. -/
theorem one_of_strict_three_eighths {f : Fn n} (hq : Quadratic f)
    (hw : 8 * wt f < 3 * 2^n) : Realizable 1 f := by
  by_cases h : Affine f
  · exact aff_ok _ h
  · obtain ⟨a,b,r,ha,hb,hr,eq,w⟩ := remove_pair f hq h
    have ar : Affine r := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨_,_,s,_,_,_,_,w'⟩ := remove_pair r hr hn
      omega
    rw [eq]
    exact add_product ha hb (aff_ok 0 ar)

#print axioms remove_pair
#print axioms flat_of_weight
#print axioms one_of_strict_three_eighths
end EightInputLifts.WeightBudget
