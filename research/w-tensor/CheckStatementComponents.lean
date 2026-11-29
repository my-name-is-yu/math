import OrdinaryRank

open WTensor

/- Emit the actual tensor entries in lexicographic binary order. The two
   identity indices, when present, precede the triples. -/
private def bit (index width slot : Nat) : Bool :=
  index.testBit (width - (slot + 1))

private def wArray (m : Nat) : List ℚ :=
  (List.range (2 ^ (3*m))).map fun i =>
    powersW (K := ℚ) m (fun j => bit i (3*m) (3*j.1.val + j.2.val))

private def iwArray : List ℚ :=
  (List.range 256).map fun i =>
    separatedIW (K := ℚ) 2 2 (fun j =>
      match j with
      | .inl b => if bit i 8 (if b then 1 else 0) then 1 else 0
      | .inr k => bit i 8 (2 + 3*k.1.val + k.2.val))

def main : IO Unit := do
  for (name, entries) in [("W", wArray 1), ("WW", wArray 2),
                          ("I2WW", iwArray), ("WWW", wArray 3)] do
    IO.println (name ++ " " ++ String.intercalate "," (entries.map toString))
