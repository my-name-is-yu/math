import Std

/-! A new AND of additively separable inputs, whose result is itself separable,
has to be local to one of the two input blocks. No assumptions on block sizes. -/
namespace DirectSumGatePurity

abbrev Pair := Bool × Bool

local instance (P : Pair → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ x y : Bool, P (x,y))
    ⟨fun h ⟨x,y⟩ => h x y, fun h x y => h (x,y)⟩

local instance (P : Pair → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ x y : Bool, P (x,y))
    ⟨fun ⟨x,y,h⟩ => ⟨(x,y),h⟩, fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,h⟩⟩

def zero : Pair := (false, false)
def add (p q : Pair) : Pair := (p.1 ^^ q.1, p.2 ^^ q.2)
def wirePair (c s t : Pair) : Pair := add (add c s) t
def product (p : Pair) : Bool := p.1 && p.2
def det (p q : Pair) : Bool := (p.1 && q.2) ^^ (p.2 && q.1)
def affine (w : Pair) (e : Bool) (p : Pair) : Bool :=
  (w.1 && p.1) ^^ (w.2 && p.2) ^^ e

private theorem rectangle : ∀ (c s t : Pair) (u0 u1 v0 v1 : Bool),
    product (wirePair c zero zero) = (u0 ^^ v0) →
    product (wirePair c s zero) = (u1 ^^ v0) →
    product (wirePair c zero t) = (u0 ^^ v1) →
    product (wirePair c s t) = (u1 ^^ v1) →
    det s t = false := by decide

private theorem orthogonal : ∀ p q : Pair,
    det p q = false → p = zero ∨ q = zero ∨ p = q := by decide

private theorem affine_on_line : ∀ c d : Pair, ∃ w : Pair, ∃ e : Bool,
    ∀ s t : Pair, (s = zero ∨ s = d) → (t = zero ∨ t = d) →
    product (wirePair c s t) = affine w e (wirePair c s t) := by decide

/-- The pair of AND inputs is represented by its value c at the chosen
basepoint and its two block contributions a,b. If the AND's result separates
as u(x)+v(y), either one block contributes no change to the input pair, or
the AND itself equals an affine combination of its two inputs. -/
theorem separated_product {A B : Type} (x0 : A) (y0 : B)
    (c : Pair) (a : A → Pair) (b : B → Pair)
    (ha0 : a x0 = zero) (hb0 : b y0 = zero)
    (u : A → Bool) (v : B → Bool)
    (h : ∀ x y, product (wirePair c (a x) (b y)) = (u x ^^ v y)) :
    (∀ x, a x = zero) ∨ (∀ y, b y = zero) ∨
    ∃ w : Pair, ∃ e : Bool, ∀ x y,
      product (wirePair c (a x) (b y)) = affine w e (wirePair c (a x) (b y)) := by
  classical
  have hd (x : A) (y : B) : det (a x) (b y) = false :=
    rectangle c (a x) (b y) (u x0) (u x) (v y0) (v y)
      (by simpa only [ha0, hb0] using h x0 y0)
      (by simpa only [hb0] using h x y0)
      (by simpa only [ha0] using h x0 y)
      (h x y)
  by_cases ha : ∀ x, a x = zero
  · exact Or.inl ha
  by_cases hb : ∀ y, b y = zero
  · exact Or.inr (Or.inl hb)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp ha
  obtain ⟨j, hj⟩ := Classical.not_forall.mp hb
  have hij : a i = b j := ((orthogonal _ _ (hd i j)).resolve_left hi).resolve_left hj
  obtain ⟨w, e, he⟩ := affine_on_line c (b j)
  refine Or.inr (Or.inr ⟨w, e, fun x y => he (a x) (b y) ?_ ?_⟩)
  · rcases orthogonal _ _ (hd x j) with hx | hzero | hx
    · exact Or.inl hx
    · exact False.elim (hj hzero)
    · exact Or.inr hx
  · rcases orthogonal _ _ (hd i y) with hzero | hy | hy
    · exact False.elim (hi hzero)
    · exact Or.inl hy
    · exact Or.inr (hy.symm.trans hij)

#print axioms separated_product
end DirectSumGatePurity
