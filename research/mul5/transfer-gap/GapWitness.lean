import Std

/-! Finite, kernel-computed certificates for the two circuits. -/

namespace QuadraticTransferGap

local infixl:65 " +ᵦ " => Bool.xor

abbrev Assignment := Fin 64

private def input (x : Assignment) (i : Nat) : Bool :=
  x.val.testBit i

private def gate (x : Assignment) (i : Nat) : Bool :=
  let a := input x 0
  let b := input x 1
  let c := input x 2
  let d := input x 3
  let e := input x 4
  let f := input x 5
  let g1 := a && b
  let g2 := c && d
  let g3 := (a +ᵦ d) && (b +ᵦ c)
  let p := g1 +ᵦ g2 +ᵦ e
  let q := g2 +ᵦ g3 +ᵦ f
  match i with
  | 0 => g1
  | 1 => g2
  | 2 => g3
  | 3 => p && q
  | 4 => (p +ᵦ a) && (q +ᵦ d)
  | 5 => (p +ᵦ b) && (q +ᵦ c)
  | _ => false

private def six (x : Assignment) : List Bool :=
  [gate x 0, gate x 1, gate x 2, gate x 3 +ᵦ gate x 4, gate x 3 +ᵦ gate x 5]

private def seven (x : Assignment) : List Bool :=
  let a := input x 0
  let b := input x 1
  let c := input x 2
  let d := input x 3
  let e := input x 4
  let f := input x 5
  let g1 := a && b
  let g2 := c && d
  let g3 := (a +ᵦ d) && (b +ᵦ c)
  let v := c +ᵦ d +ᵦ f
  [g1, g2, g3, g1 +ᵦ g2 +ᵦ (a && v) +ᵦ (d && e),
    g1 +ᵦ g2 +ᵦ (b && v) +ᵦ (c && e)]

def target (x : Assignment) : List Bool :=
  let a := input x 0
  let b := input x 1
  let c := input x 2
  let d := input x 3
  let e := input x 4
  let f := input x 5
  let ab := a && b
  let cd := c && d
  [ab, cd, ab +ᵦ (a && c) +ᵦ (b && d) +ᵦ cd,
    ab +ᵦ (a && c) +ᵦ (a && d) +ᵦ cd +ᵦ (d && e) +ᵦ (a && f),
    ab +ᵦ (b && c) +ᵦ (b && d) +ᵦ cd +ᵦ (c && e) +ᵦ (b && f)]

/-- The six sequential ANDs compute the five specified quadratic forms. -/
theorem six_computes : ∀ x : Assignment, six x = target x := by decide

/-- Seven affine products suffice for the same five forms. -/
theorem seven_computes : ∀ x : Assignment, seven x = target x := by decide

private def coefficient (f : Assignment → Bool) (s : Assignment) : Bool :=
  (List.finRange 64).foldl
    (fun a x => if x.val &&& s.val == x.val then a +ᵦ f x else a) false

private def degree (s : Assignment) : Nat :=
  (List.range 6).countP s.val.testBit

private def highCoefficient (i : Nat) (s : Assignment) : Bool :=
  if 3 ≤ degree s then coefficient (fun x => gate x i) s else false

private def commonHigh (s : Assignment) : Bool :=
  [7, 11, 13, 14, 15, 19, 21, 26, 35, 44].contains s.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The first three high projections are zero. The last three are the
same nonzero vector, so the high part of the wire space has rank one. -/
theorem high_projections :
    commonHigh (7 : Assignment) = true ∧
    ∀ s : Assignment,
      [highCoefficient 0 s, highCoefficient 1 s, highCoefficient 2 s,
        highCoefficient 3 s, highCoefficient 4 s, highCoefficient 5 s] =
        [false, false, false, commonHigh s, commonHigh s, commonHigh s] := by decide

#print axioms six_computes
#print axioms seven_computes
#print axioms high_projections

end QuadraticTransferGap
