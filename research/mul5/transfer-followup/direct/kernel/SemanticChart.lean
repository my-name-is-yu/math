import Flatten
import BooleanShadows
import Mathlib.Tactic.FinCases

namespace SemanticChart
open BooleanShadows
open SevenInputLifts.Semantic
def val : Bool → F | false => 0 | true => 1
def bit (a : F) : Bool := decide (a = 1)
@[simp] theorem val_false : val false = 0 := rfl
@[simp] theorem val_true : val true = 1 := rfl
@[simp] theorem val_xor (a b : Bool) : val (a ^^ b) = val a + val b := by cases a <;> cases b <;> decide
@[simp] theorem val_and (a b : Bool) : val (a && b) = val a * val b := by cases a <;> cases b <;> decide
@[simp] theorem val_bit (x : F) : val (bit x) = x := by revert x; decide
@[simp] theorem bit_add (x y : F) : bit (x+y) = (bit x ^^ bit y) := by revert x y; decide
@[simp] theorem bit_zero : bit 0 = false := by decide

variable {A : Type} [AddCommGroup A] [Module F A]

structure Chart (A : Type) [AddCommGroup A] [Module F A] (n : ℕ) where
  encode : A → Cube n
  zero : encode 0 = origin n
  add : ∀ a b, encode (a+b) = shift n (encode a) (encode b)

def value {n : ℕ} (c : Chart A n) (f : Fn n) : A → F := fun a => val (f (c.encode a))

def shadow {n : ℕ} (c : Chart A n) (f : Fn n) : Shadow A := (affines A).mkQ (value c f)

theorem old_affine {n : ℕ} (c : Chart A n) {f : Fn n} (h : Affine f) :
    value c f ∈ affines A := by
  let k := value c f 0
  have eq (x y : A) : value c f (x+y) + value c f x = value c f y + k := by
    have hh := congrArg val (h (c.encode y) (c.encode x))
    simp only [delta, shift_origin, val_xor] at hh
    simpa only [value, c.add, k, c.zero] using hh
  have double : ∀ u : F, u + u = 0 := by decide
  let l : A →ₗ[F] F := {
    toFun := fun a => value c f a + k
    map_add' := by
      intro x y
      calc
        value c f (x+y) + k =
            (value c f (x+y) + value c f x) + value c f x + k := by rw [add_assoc (value c f (x+y)), double, add_zero]
        _ = (value c f x + k) + (value c f y + k) := by rw [eq]; ring
    map_smul' := by
      intro s x
      fin_cases s <;> simp [k, double]
  }
  refine ⟨l, k, fun x => ?_⟩
  change value c f x = (value c f x + k) + k
  simp [add_assoc,double]

theorem available {n : ℕ} (c : Chart A n) (gs : List (Fn n)) {f : Fn n}
    (h : Available gs f) :
    shadow c f ∈ Submodule.span F (Set.range (fun i : Fin gs.length => shadow c gs[i])) := by
  have hs (x y : Fn n) : shadow c (plus x y) = shadow c x + shadow c y := by
    unfold shadow
    rw [← map_add]
    exact congrArg (affines A).mkQ (funext (fun a => val_xor (x (c.encode a)) (y (c.encode a))))
  induction h with
  | affine hf =>
    have z : shadow c _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (old_affine c hf)
    rw [z]; exact Submodule.zero_mem _
  | gate hg =>
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem hg
    exact Submodule.subset_span ⟨⟨i,hi⟩, congrArg (shadow c) h⟩
  | add a b ia ib =>
    rw [hs]; exact Submodule.add_mem _ ia ib

theorem flat_products {n : ℕ} (c : Chart A n) {gs : List (Fn n)}
    (h : Circuit true gs) : ∀ g ∈ gs, IsProduct A (shadow c g) := by
  induction h with
  | empty => simp
  | @step old p q _ _ _ hflat ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨hp,hq⟩ := hflat rfl
      exact ⟨value c p, old_affine c hp, value c q, old_affine c hq,
        congrArg (affines A).mkQ (funext (fun _ => val_and _ _))⟩
    · exact ih _ hg

theorem physical_to_flat {n : ℕ} (c : Chart A n) (T : Submodule F (Shadow A))
    {gs : List (Fn n)} (built : Circuit false gs) (quad : ∀ g ∈ gs, Quadratic g)
    (readouts : T ≤ Submodule.span F {q | ∃ f, Available gs f ∧ q = shadow c f}) :
    ∃ G : Fin gs.length → Shadow A, (∀ i, IsProduct A (G i)) ∧ T ≤ Submodule.span F (Set.range G) := by
  obtain ⟨new, hflat, hlen, hall⟩ := flatten built quad
  let e := finCongr hlen.symm
  let G (i : Fin new.length) := shadow c new[i]
  refine ⟨G ∘ e, fun i => flat_products c hflat _ (List.getElem_mem _), ?_⟩
  rw [e.surjective.range_comp G]
  apply readouts.trans
  rw [Submodule.span_le]
  rintro q ⟨f,hf,rfl⟩
  exact available c new (hall f hf)
end SemanticChart
