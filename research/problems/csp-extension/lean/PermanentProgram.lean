import PermanentLayout
import PermanentBatch

namespace PermanentMod.Program
open Groundwork Groundwork.Prog WeightedCSP WeightedCSP.Input Layout Scalar
abbrev W := List Bool
def n (x : W) := field (raw x)
def m (x : W) := modulus (n x) (prec x)
def iVal (x : W) (y : ℕ) := min (y/count x) (n x)
def jVal (x : W) (y : ℕ) := y%count x
def z (x : W) (y : ℕ) := scale (n x) (prec x)*iVal x y
def h (x : W) := rounds (n x) (prec x)
def array (x : W) := Host.matrix (n x) fun u v => natAt (tail (raw x)) (prec x) (u*n x+v)
def inverse (x : W) (y : ℕ) := Host.inverse (n x) (m x) (z x y) (n x) (h x) (array x)
def Bcell (x : W) (y u v : ℕ) := Host.cap (m x) ((if u=v then 1 else 0)+z x y*Host.atCell (n x) (array x) u v)
def Ucell (x : W) (y u v : ℕ) := Host.cap (m x) (Host.atCell (n x) (inverse x y) u v)
def wBits (x : W) := (m x).bits.length
def fget (x : W) (y f : ℕ) := get x (jVal x y) f
def rowData (x : W) (y r : ℕ) :=
  let a := fget x y (5+3*r)
  let b := fget x y (6+3*r)
  let kind := fget x y (7+3*r)
  ((min a b : ℕ):ℤ)::((max a b : ℕ):ℤ)::
    (List.range (n x*n x)).map fun j =>
      let u := j/n x
      let v := j%n x
      let l := if a≤b then u else v
      let t := if a≤b then v else u
      chooseWeight kind (Bcell x y l t) (Ucell x y l t) l t

def build (p : Batch.Arg) : W :=
  let x := p.1
  let y := p.2
  let v := fget x y 0
  let m := fget x y 1
  let w := Raw.width v (wBits x)
  Serial.header m (Serial.header v (Serial.header (n x) (Serial.header w
    (List.replicate (v*v) false ++ ((List.range m).flatMap (rowData x y)).flatMap (Serial.packet w)))))

def choose (n i : ℕ) := Host.fact n / (Host.fact i * Host.fact (n-i))
theorem choose_ok {i n : ℕ} (hi : i≤n) : choose n i=n.choose i := by
  simp only [choose,Host.fact_ok]
  rw [← Nat.choose_mul_factorial_mul_factorial hi, Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]

def weight (p : Batch.Arg) : ℤ :=
  let x := p.1
  let y := p.2
  let i := iVal x y
  let det := Host.detVal (n x) (m x) (z x y) (h x) (array x)
  let v : ℤ := choose (n x) i * (fget x y 2 : ℤ) * det
  if (n x-i+fget x y 3)%2=0 then v else -v

def num (x : W) := if n x<2 then 0 else (n x+1)*count x
def unsignedMod (s : ℤ) (d : ℕ) :=
  if s<0 then Host.sub d 0 s.natAbs else Host.cap d s.natAbs
def finish (p : W×ℤ) : W :=
  let x := p.1
  let k := prec x
  if n x=0 then toWord k (1%2^k)
  else if n x=1 then toWord k (natAt (tail (raw x)) k 0)
  else toWord k (unsignedMod p.2 (m x)/divisor (n x) k)

theorem umod_eq (s : ℤ) {d : ℕ} (hd : 0<d) : (unsignedMod s d:ℤ) = s%d := by
  have h : (unsignedMod s d : ZMod d)=(s : ZMod d) := by
    unfold unsignedMod
    split_ifs with h
    · rw [Host.cast_sub hd]; simp [abs_of_neg h]
    · rw [Host.cast_cap hd]; simp [abs_of_nonneg (le_of_not_gt h)]
  have lt : unsignedMod s d < d := by
    unfold unsignedMod Host.sub Host.cap
    split <;> rw [max_eq_right (by omega : 1≤d)] <;> apply Nat.mod_lt _ hd
  let _ : NeZero d := ⟨hd.ne'⟩
  have hh := congrArg (fun u : ZMod d => (u.val:ℤ)) h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt lt,ZMod.val_intCast] using hh

end PermanentMod.Program
