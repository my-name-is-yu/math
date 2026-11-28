import Std

namespace EightInputLifts

structure Affine (n : Nat) where
  coefficients : BitVec n
  bias : Bool

def Affine.eval (a : Affine n) (x : BitVec n) : Bool :=
  ((a.coefficients &&& x).cpop).getLsbD 0 ^^ a.bias

/-- One affine product in coordinates adapted to the distinguished slice.
The two bits are the coefficients of the extra input in the factors. -/
structure Gate (n m : Nat) where
  left : Affine n
  right : Affine n
  column : Fin m → Bool
  alpha : Bool
  beta : Bool

def Gate.eval (g : Gate n m) (i : Fin m) (x : BitVec n) (z : Bool) :=
  g.column i && ((g.left.eval x ^^ (z && g.alpha)) && (g.right.eval x ^^ (z && g.beta)))

def Gate.slope (g : Gate n m) (i : Fin m) (x : BitVec n) :=
  g.column i && ((g.alpha && g.right.eval x) ^^ (g.beta && g.left.eval x))

def Gate.offset (g : Gate n m) (i : Fin m) := g.column i && (g.alpha && g.beta)

private theorem gateIdentity (c a b u v : Bool) :
    (c && ((a ^^ u) && (b ^^ v))) =
      ((c && (a && b)) ^^ (c && ((u && b) ^^ (v && a))) ^^ (c && (u && v))) := by decide +revert

private def sumRows {G : Type} (f : G → Bool) : List G → Bool
  | [] => false
  | g :: gs => f g ^^ sumRows f gs

private theorem sum_add {G : Type} (f h : G → Bool) (gs : List G) :
    sumRows (fun g => f g ^^ h g) gs = (sumRows f gs ^^ sumRows h gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [sumRows,ih]
    have shuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert
    exact shuffle ..

def eval (gs : List (Gate n m)) (readout : Fin m → Affine n) (extra : Fin m → Bool)
    (i : Fin m) (x : BitVec n) (z : Bool) :=
  (readout i).eval x ^^ (z && extra i) ^^ sumRows (fun g => g.eval i x z) gs

def slopes (gs : List (Gate n m)) (i : Fin m) (x : BitVec n) :=
  sumRows (fun g => g.slope i x) gs

def offsets (gs : List (Gate n m)) (i : Fin m) := sumRows (fun g => g.offset i) gs

theorem slice_difference (gs : List (Gate n m)) (rd : Fin m → Affine n) (e : Fin m → Bool)
    (i : Fin m) (x : BitVec n) :
    (eval gs rd e i x true ^^ eval gs rd e i x false) = (slopes gs i x ^^ (e i ^^ offsets gs i)) := by
  have single (g : Gate n m) :
      g.eval i x true = (g.eval i x false ^^ g.slope i x ^^ g.offset i) := by
    simpa [Gate.eval,Gate.slope,Gate.offset] using
      gateIdentity (g.column i) (g.left.eval x) (g.right.eval x) g.alpha g.beta
  simp only [eval,Bool.true_and,Bool.false_and,Bool.xor_false,single,sum_add,slopes,offsets]
  generalize (rd i).eval x = a
  generalize e i = b
  generalize sumRows (fun g => g.eval i x false) gs = c
  generalize sumRows (fun g => g.slope i x) gs = d
  generalize sumRows (fun g => g.offset i) gs = h
  decide +revert

/-- Target slopes are attainable with exactly k affine products iff a k-product
representation of the slice has those slopes in its factor-toggle space up to
a constant in each output. Factors and output coefficients can vary freely.
The statement includes constant factors, repeated products and zero readouts. -/
theorem extension_iff (k : Nat) (q l : Fin m → BitVec n → Bool) :
    (∃ (gs : List (Gate n m)) (rd : Fin m → Affine n) (e : Fin m → Bool),
      gs.length = k ∧ ∀ i x z, eval gs rd e i x z = (q i x ^^ (z && l i x))) ↔
    (∃ (gs : List (Gate n m)) (rd : Fin m → Affine n) (c : Fin m → Bool),
      gs.length = k ∧ (∀ i x, eval gs rd (fun _ => false) i x false = q i x) ∧
      ∀ i x, l i x = (slopes gs i x ^^ c i)) := by
  constructor
  · rintro ⟨gs,rd,e,h,output⟩
    refine ⟨gs,rd,fun i => e i ^^ offsets gs i,h,?_,?_⟩
    · intro i x
      simpa [eval] using output i x false
    · intro i x
      have pair := slice_difference gs rd e i x
      rw [output,output] at pair
      have cancel (a b : Bool) : ((a ^^ b) ^^ a) = b := by decide +revert
      simpa only [Bool.true_and,Bool.false_and,Bool.xor_false,cancel] using pair
  · rintro ⟨gs,rd,c,h,slice,slope⟩
    let e := fun i => c i ^^ offsets gs i
    refine ⟨gs,rd,e,h,?_⟩
    intro i x z
    have base : eval gs rd e i x false = q i x := by simpa [eval] using slice i x
    cases z with
    | false => simpa using base
    | true =>
      have pair := slice_difference gs rd e i x
      rw [base] at pair
      have cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by decide +revert
      simp only [e,cancel] at pair
      rw [slope i x]
      simp only [Bool.true_and]
      rw [← pair]
      have cancel' (a b : Bool) : a = (b ^^ (a ^^ b)) := by decide +revert
      exact cancel' ..

#print axioms slice_difference
#print axioms extension_iff
end EightInputLifts
