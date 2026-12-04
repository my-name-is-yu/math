import HafnianAdvice
import HafnianNumericPoly
namespace HafnianMod.Wire
open Groundwork WeightedCSP WeightedCSP.Input
abbrev W := List Bool
abbrev Arg := W×ℕ
def dim (x : W) := PermanentMod.Program.n (PermanentMod.Layout.raw x)
def precn (x : W) := PermanentMod.Layout.prec (PermanentMod.Layout.raw x)
def grid (x : W) := PermanentMod.Program.array (PermanentMod.Layout.raw x)
def modn (x : W) := Numeric.modSize (dim x) (precn x)
def roundAt (x : W) (y : ℕ) := min (y/PermanentMod.Layout.count x) (dim x/2)
def evalAt (x : W) (y : ℕ) := point (dim x) (precn x) (roundAt x y)
def steps (x : W) := iterations (dim x) (precn x)
def capBits (x : W) := (modn x).bits.length
def bc (x : W) (y a b : ℕ) := Numeric.bEntry (dim x) (modn x) (evalAt x y) (grid x) a b
def uc (x : W) (y a b : ℕ) :=
  Numeric.uEntry (dim x) (modn x) (evalAt x y) (steps x) (grid x) (dim x*dim x) a b
def sc (x : W) (y : ℕ) := Numeric.scalar (dim x) (modn x) (evalAt x y) (steps x) (grid x)
abbrev fieldOf := PermanentMod.Program.fget
def rowData (x : W) (y r : ℕ) :=
  let a := fieldOf x y (5+3*r)
  let b := fieldOf x y (6+3*r)
  let kind := fieldOf x y (7+3*r)
  (a:ℤ)::(b:ℤ)::(List.range (dim x*dim x)).map fun j =>
    let u:=j/dim x
    let v:=j%dim x
    PermanentMod.Layout.chooseWeight kind (bc x y u v) (uc x y u v) u v
def build (p : Arg) : W :=
  let x:=p.1
  let y:=p.2
  let v:=fieldOf x y 0
  let m:=fieldOf x y 1
  let w:=Raw.width v (capBits x)
  Serial.header m (Serial.header v (Serial.header (dim x) (Serial.header w
    (List.replicate (v*v) false ++ ((List.range m).flatMap (rowData x y)).flatMap (Serial.packet w)))))
def weight (p : Arg) : ℤ :=
  let x:=p.1
  let y:=p.2
  let i:=roundAt x y
  let h:=dim x/2
  let mag : ℤ:=PermanentMod.Program.choose h i * (fieldOf x y 2 : ℤ) * (sc x y:ℤ)
  if (h-i+fieldOf x y 3)%2=0 then mag else -mag
def num (x : W) := if dim x<2 ∨ dim x%2≠0 then 0 else (dim x/2+1)*PermanentMod.Layout.count x
def finish (p : W×ℤ) : W :=
  let x:=p.1
  let n:=dim x
  let k:=precn x
  if n=0 then toWord k (1%2^k)
  else toWord k (PermanentMod.Program.unsignedMod p.2 (modn x)/denom n k)
end HafnianMod.Wire
