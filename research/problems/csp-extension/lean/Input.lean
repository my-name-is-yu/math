import Wires
import ClauseBound.ParityChecks.CertLib
import ToTuring.Lib.List3
import PaddedDescent.F.FuelCert

namespace WeightedCSP.Input

open Finset Groundwork Groundwork.Prog PaddedDescent.F

abbrev Word := List Bool

/-- Three self-delimiting unary header fields v,n,w followed by a dense
adjacency bitmap, then the unary and binary signed tables in row-major order. -/
def field (x : Word) := (x.takeWhile id).length
def tail (x : Word) := x.drop (field x + 1)
def vertices (x : Word) := field x
def domain (x : Word) := field (tail x)
def precision (x : Word) := field (tail (tail x))
def payload (x : Word) := tail (tail (tail x))
def edge (x : Word) (a b : ℕ) : Bool :=
  (payload x).getD (min a b * vertices x + max a b) false
def signed (x : Word) (i : ℕ) : ℤ :=
  let k := (vertices x)^2 + i*(precision x + 1)
  let t : ℤ := ofWord (((payload x).drop (k+1)).take (precision x))
  if (payload x).getD k false then -t else t
def unaryWeight (x : Word) (a u : ℕ) : ℤ := signed x (a * domain x + u)
def pairWeight (x : Word) (a b u v : ℕ) : ℤ :=
  signed x (vertices x * domain x + (((a*vertices x + b)*domain x + u)*domain x + v))

def model (x : Word) : Instance (vertices x) (domain x) where
  adjacent a b := edge x a b
  symm a b := by simp only [edge, min_comm _ (b:ℕ), max_comm _ (b:ℕ)]
  unary a u := unaryWeight x a u
  table a b u v := pairWeight x a b u v

theorem signed_bound (x : Word) (i : ℕ) : |signed x i| ≤ (2:ℤ)^(precision x) := by
  simp only [signed]
  split <;> simp only [abs_neg, Int.abs_natCast]
  all_goals
    exact_mod_cast (ofWord_lt _).le.trans (Nat.pow_le_pow_right (by decide : 0<2) (List.length_take_le _ _))

theorem model_bits (x : Word) : (model x).BitsLE (precision x) :=
  ⟨fun _ _ => signed_bound _ _, fun _ _ _ _ => signed_bound _ _⟩

variable {A : Type} [Enc A]
@[fun_prop] theorem field_unary {x : A → Word} (hx : PolyT x) : Unary fun a => field (x a) :=
  Unary.of_length (by fun_prop : PolyT fun a => (x a).takeWhile id)
@[fun_prop] theorem field_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => field (x a) := (field_unary hx).poly
@[fun_prop] theorem tail_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => tail (x a) := by unfold tail; fun_prop
@[fun_prop] theorem vertices_unary {x : A → Word} (hx : PolyT x) : Unary fun a => vertices (x a) := field_unary hx
@[fun_prop] theorem vertices_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => vertices (x a) := (vertices_unary hx).poly
@[fun_prop] theorem domain_unary {x : A → Word} (hx : PolyT x) : Unary fun a => domain (x a) := field_unary (tail_poly hx)
@[fun_prop] theorem domain_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => domain (x a) := (domain_unary hx).poly
@[fun_prop] theorem prec_unary {x : A → Word} (hx : PolyT x) : Unary fun a => precision (x a) := field_unary (tail_poly (tail_poly hx))
@[fun_prop] theorem prec_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => precision (x a) := (prec_unary hx).poly
@[fun_prop] theorem payload_poly {x : A → Word} (hx : PolyT x) : PolyT fun a => payload (x a) := by unfold payload; fun_prop
@[fun_prop] theorem edge_poly {x : A → Word} {a b : A → ℕ} (hx : PolyT x) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun i => edge (x i) (a i) (b i) := by unfold edge; fun_prop
@[fun_prop] theorem signed_poly {x : A → Word} {j : A → ℕ} (hx : PolyT x) (hj : PolyT j) :
    PolyT fun i => signed (x i) (j i) := by unfold signed; simp only [pow_two]; fun_prop
@[fun_prop] theorem unaryWeight_poly {x : A → Word} {a b : A → ℕ} (hx : PolyT x) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun i => unaryWeight (x i) (a i) (b i) := by unfold unaryWeight; fun_prop
@[fun_prop] theorem pairWeight_poly {x : A → Word} {a b u v : A → ℕ} (hx : PolyT x) (ha : PolyT a)
    (hb : PolyT b) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun i => pairWeight (x i) (a i) (b i) (u i) (v i) := by unfold pairWeight; fun_prop

end WeightedCSP.Input
