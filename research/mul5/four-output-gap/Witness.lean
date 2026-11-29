import Std

namespace FourOutputGap

abbrev Input := Fin 64
abbrev Four := Bool × Bool × Bool × Bool

private def bit (i : Nat) (x : Input) := x.val.testBit i

private def u (x : Input) := bit 0 x && (bit 1 x ^^ bit 3 x)
private def v (x : Input) := (bit 0 x ^^ bit 2 x) && bit 3 x
private def w (x : Input) :=
  (((bit 0 x ^^ bit 1 x ^^ bit 2 x) && (bit 0 x ^^ bit 3 x)) ^^ bit 0 x)
private def p (x : Input) := u x ^^ w x ^^ bit 4 x
private def q (x : Input) := u x ^^ v x ^^ bit 5 x
private def high (i : Fin 3) (x : Input) :=
  match i.val with
  | 0 => p x && q x
  | 1 => (p x ^^ bit 0 x) && (q x ^^ bit 3 x)
  | _ => (p x ^^ bit 1 x) && (q x ^^ bit 2 x)

def six (x : Input) : Four :=
  (u x ^^ w x, u x ^^ v x, high 0 x ^^ high 1 x, high 0 x ^^ high 2 x ^^ u x)

def seven (x : Input) : Four :=
  (u x ^^ w x, u x ^^ v x,
   w x ^^ (bit 0 x && (bit 2 x ^^ bit 5 x)) ^^ (bit 3 x && bit 4 x),
   v x ^^ (bit 1 x && bit 5 x) ^^ (bit 2 x && (bit 0 x ^^ bit 1 x ^^ bit 4 x)))

def target (x : Input) : Four :=
  let a := bit 0 x
  let b := bit 1 x
  let c := bit 2 x
  let d := bit 3 x
  let e := bit 4 x
  let f := bit 5 x
  ((a && c) ^^ (b && d) ^^ (c && d), (a && b) ^^ (c && d),
   (a && b) ^^ (a && d) ^^ (a && f) ^^ (b && d) ^^ (c && d) ^^ (d && e),
   (a && c) ^^ (a && d) ^^ (b && c) ^^ (b && f) ^^ (c && d) ^^ (c && e))

theorem both_compute : ∀ x : Input, six x = target x ∧ seven x = target x := by decide

private def degree (m : Input) := (List.range 6).countP m.val.testBit
private def coefficient (f : Input → Bool) (m : Input) : Bool :=
  (List.finRange 64).foldl
    (fun acc x => if x.val &&& m.val == x.val then acc ^^ f x else acc) false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem same_nonzero_high :
    coefficient (high 0) 15 = true ∧
    ∀ m : Input, 3 ≤ degree m →
      coefficient u m = false ∧ coefficient v m = false ∧ coefficient w m = false ∧
      coefficient (high 1) m = coefficient (high 0) m ∧
      coefficient (high 2) m = coefficient (high 0) m := by decide

#print axioms both_compute
#print axioms same_nonzero_high

end FourOutputGap
