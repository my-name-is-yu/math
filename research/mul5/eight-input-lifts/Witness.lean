import Std

/-! Physical gate lists, with free XOR readouts. Bit positions 0 through 7
are input wires. Gate j is appended at bit 8+j. -/
namespace EightInputLifts.Witness

abbrev Input := Fin 256
def select (m w : BitVec 17) : Bool := ((m &&& w).cpop).getLsbD 0
def appendGates : List (BitVec 17 × BitVec 17) → Nat → BitVec 17 → BitVec 17
  | [], _, w => w
  | (a,b) :: gs, j, w => appendGates gs (j+1)
      (w ||| (if select a w && select b w then (1#17 <<< j) else 0#17))

def wires (gs : List (BitVec 17 × BitVec 17)) (x : Input) :=
  appendGates gs 8 (.ofNat 17 x.val)

def readout (rows : List (BitVec 17)) (w : BitVec 17) : List Bool :=
  rows.map (select · w)

def generalGates : List (BitVec 17 × BitVec 17) :=
  [(136,9), (37,54), (35,49), (89,93), (3,60), (4184,94), (4160,93)]
def generalRows : List (BitVec 17) := [25396, 3924, 5637]

def flatGates : List (BitVec 17 × BitVec 17) :=
  [(136,9), (37,54), (24,94), (35,49), (89,93), (60,63), (64,3)]
def flatRows : List (BitVec 17) := [26376, 6996, 10809]

def fieldThreeGates : List (BitVec 17 × BitVec 17) :=
  [(7,16), (2,192), (5,208), (10,224), (3,128), (9,96), (13,64), (1,176)]
def fieldThreeRows : List (BitVec 17) := [61440, 13568, 60928]

def fieldFourGates : List (BitVec 17 × BitVec 17) :=
  [(1,16), (12,192), (13,208), (14,224), (8,128), (6,96), (15,240), (4,64), (11,176)]
def fieldFourRows : List (BitVec 17) := [11008, 62976, 94208, 83200]

private def bit (x : Input) (i : Nat) : Bool := x.val.testBit i
def liftedTarget (x : Input) : List Bool := [
  (bit x 0 && bit x 1) ^^ (bit x 0 && bit x 6) ^^ (bit x 1 && bit x 6) ^^ (bit x 2 && bit x 3) ^^ (bit x 3 && bit x 6) ^^ (bit x 4 && bit x 5) ^^ (bit x 4 && bit x 6) ^^ (bit x 0 && bit x 7) ^^ (bit x 3 && bit x 7),
  (bit x 0 && bit x 3) ^^ (bit x 0 && bit x 5) ^^ (bit x 1 && bit x 2) ^^ (bit x 1 && bit x 4) ^^ (bit x 2 && bit x 3) ^^ (bit x 2 && bit x 6) ^^ (bit x 0 && bit x 7) ^^ (bit x 3 && bit x 7),
  (bit x 0 && bit x 3) ^^ (bit x 0 && bit x 4) ^^ (bit x 1 && bit x 3) ^^ (bit x 1 && bit x 5) ^^ (bit x 2 && bit x 4)]

def returned (x : Input) := (bit x 0 && bit x 2) ^^ (bit x 1 && bit x 2) ^^ (bit x 3) ^^ (bit x 0 && bit x 3) ^^ (bit x 2 && bit x 3) ^^ (bit x 4) ^^ (bit x 0 && bit x 4) ^^ (bit x 2 && bit x 4) ^^ (bit x 0 && bit x 5) ^^ (bit x 1 && bit x 5) ^^ (bit x 0 && bit x 6) ^^ (bit x 1 && bit x 6) ^^ (bit x 3 && bit x 6) ^^ (bit x 4 && bit x 6)

def fieldMul (a b : BitVec 4) : BitVec 4 :=
  let xt (v : BitVec 4) := (v <<< 1) ^^^ (if v[3] then 3#4 else 0#4)
  (if b[0] then a else 0#4) ^^^ (if b[1] then xt a else 0#4) ^^^
  (if b[2] then xt (xt a) else 0#4) ^^^ (if b[3] then xt (xt (xt a)) else 0#4)

def fieldValue (x : Input) := fieldMul (.ofNat 4 x.val) (.ofNat 4 (x.val / 16))

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem both_compute : ∀ x : Input,
    readout generalRows (wires generalGates x) = liftedTarget x ∧
    readout flatRows (wires flatGates x) = liftedTarget x := by decide

theorem quadratic_return : ∀ x : Input, let w := wires generalGates x
    (w[13] ^^ w[14]) = returned x := by decide

private def cubic (i : Nat) := (List.finRange 8).foldl (fun acc k =>
  acc ^^ (wires generalGates ⟨k.val, by omega⟩).getLsbD i) false

theorem nonzero_cubic : cubic 13 = true ∧ cubic 14 = true := by decide

theorem field_gates : ∀ x : Input, let w := fieldValue x
    readout fieldThreeRows (wires fieldThreeGates x) = [w[0],w[1],w[2]] ∧
    readout fieldFourRows (wires fieldFourGates x) = [w[0],w[1],w[2],w[3]] := by decide

#print axioms both_compute
#print axioms quadratic_return
#print axioms nonzero_cubic
#print axioms field_gates
end EightInputLifts.Witness
