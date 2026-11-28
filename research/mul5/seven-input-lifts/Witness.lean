import Std

namespace SevenInputLifts

abbrev Input := Fin 128
abbrev Triple := Bool × Bool × Bool
private def bit (x : Input) (i : Nat) := x.val.testBit i

private def general1 (x : Input) := (bit x 3) && (bit x 0 ^^ bit x 3)
private def general2 (x : Input) := (bit x 0 ^^ bit x 2 ^^ bit x 5) && (bit x 1 ^^ bit x 2 ^^ bit x 4 ^^ bit x 5)
private def general3 (x : Input) := (bit x 0 ^^ bit x 1 ^^ bit x 5) && (bit x 0 ^^ bit x 4 ^^ bit x 5)
private def general4 (x : Input) := (bit x 0 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6) && (bit x 0 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6)
private def general5 (x : Input) := (bit x 0 ^^ bit x 1) && (bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 5)
private def general6 (x : Input) := (bit x 3 ^^ bit x 4 ^^ bit x 6 ^^ general5 x) && (bit x 1 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6)
private def general7 (x : Input) := (bit x 6 ^^ general5 x) && (bit x 0 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6)
def general (x : Input) : Triple :=
  (bit x 2 ^^ bit x 4 ^^ bit x 5 ^^ general1 x ^^ general2 x ^^ general6 x ^^ general7 x,
   bit x 2 ^^ bit x 4 ^^ bit x 6 ^^ general1 x ^^ general2 x ^^ general3 x ^^ general4 x,
   bit x 0 ^^ bit x 2 ^^ general2 x ^^ general3 x ^^ general5 x)

private def flat1 (x : Input) := (bit x 3) && (bit x 0 ^^ bit x 3)
private def flat2 (x : Input) := (bit x 0 ^^ bit x 2 ^^ bit x 5) && (bit x 1 ^^ bit x 2 ^^ bit x 4 ^^ bit x 5)
private def flat3 (x : Input) := (bit x 3 ^^ bit x 4) && (bit x 1 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6)
private def flat4 (x : Input) := (bit x 0 ^^ bit x 1 ^^ bit x 5) && (bit x 0 ^^ bit x 4 ^^ bit x 5)
private def flat5 (x : Input) := (bit x 0 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6) && (bit x 0 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 6)
private def flat6 (x : Input) := (bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 5) && (bit x 0 ^^ bit x 1 ^^ bit x 2 ^^ bit x 3 ^^ bit x 4 ^^ bit x 5)
private def flat7 (x : Input) := (bit x 6) && (bit x 0 ^^ bit x 1)
def flat (x : Input) : Triple :=
  (bit x 3 ^^ flat1 x ^^ flat2 x ^^ flat3 x ^^ flat6 x ^^ flat7 x,
   bit x 2 ^^ bit x 4 ^^ bit x 6 ^^ flat1 x ^^ flat2 x ^^ flat4 x ^^ flat5 x,
   bit x 0 ^^ bit x 3 ^^ bit x 4 ^^ bit x 5 ^^ flat2 x ^^ flat4 x ^^ flat6 x)

def target (x : Input) : Triple :=
  ((bit x 0 && bit x 1) ^^ (bit x 2 && bit x 3) ^^ (bit x 4 && bit x 5) ^^ (bit x 0 && bit x 6) ^^ (bit x 1 && bit x 6) ^^ (bit x 3 && bit x 6) ^^ (bit x 4 && bit x 6),
   (bit x 1 && bit x 2) ^^ (bit x 0 && bit x 3) ^^ (bit x 2 && bit x 3) ^^ (bit x 1 && bit x 4) ^^ (bit x 0 && bit x 5) ^^ (bit x 2 && bit x 6),
   (bit x 0 && bit x 3) ^^ (bit x 1 && bit x 3) ^^ (bit x 0 && bit x 4) ^^ (bit x 2 && bit x 4) ^^ (bit x 1 && bit x 5))

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem circuits_correct : ∀ x : Input, general x = target x ∧ flat x = target x := by decide

def quadraticReturn (x : Input) :=
  (bit x 0 && bit x 2) ^^ (bit x 1 && bit x 2) ^^ (bit x 3) ^^ (bit x 0 && bit x 3) ^^ (bit x 2 && bit x 3) ^^ (bit x 4) ^^ (bit x 0 && bit x 4) ^^ (bit x 2 && bit x 4) ^^ (bit x 0 && bit x 5) ^^ (bit x 1 && bit x 5) ^^ (bit x 0 && bit x 6) ^^ (bit x 1 && bit x 6) ^^ (bit x 3 && bit x 6) ^^ (bit x 4 && bit x 6)

theorem cancellation : ∀ x : Input, (general6 x ^^ general7 x) = quadraticReturn x := by decide

private def cubicCoefficient (f : Input → Bool) :=
  (List.finRange 8).foldl (fun acc x => acc ^^ f ⟨x.val, by omega⟩) false

theorem nonzero_cubic : cubicCoefficient general6 = true ∧ cubicCoefficient general7 = true := by decide

#print axioms circuits_correct
#print axioms cancellation
#print axioms nonzero_cubic

end SevenInputLifts
