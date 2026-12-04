import UniformDirectMachine
import PermanentProgramTable

namespace PermanentMod.Uniform.Wire
open WeightedCSP Groundwork Groundwork.Prog WeightedCSP.Input Direct Host
abbrev W := List Bool
/-- A code consists of t, a, k ordered pairs of endpoint labels, and 2k
images of a permutation. All unused digits must vanish. -/
def radix (k : ℕ) := 2*k+2
def width (k : ℕ) := 4*k+2
def codeCount (k : ℕ) := (radix k)^(width k)
def fieldAt (k j i : ℕ) := (j/(radix k)^(min i (width k)))%radix k
def level (k j : ℕ) := fieldAt k j 0
def arity (k j : ℕ) := fieldAt k j 1
def endpoint (k j e side : ℕ) := fieldAt k j (2+2*e+side)
def perm (k j i : ℕ) := fieldAt k j (2+2*k+i)
def edgeId (k j e : ℕ) := (radix k)*endpoint k j e 0+endpoint k j e 1
def allUp (n : ℕ) (f : ℕ→Bool) : Bool := decide (sumUp n (fun i => if f i then 0 else 1)=0)
def valid (k j : ℕ) : Bool :=
  let t := level k j
  let a := arity k j
  (t<k && a≤2*t) &&
  allUp k (fun e => if e<t then
    endpoint k j e 0<a && endpoint k j e 1<a &&
      allUp t (fun l => !(e<l) || edgeId k j e<edgeId k j l)
    else endpoint k j e 0=0 && endpoint k j e 1=0) &&
  allUp a (fun i => !(allUp t fun e => endpoint k j e 0!=i && endpoint k j e 1!=i)) &&
  allUp (2*k) (fun i => if i<a then perm k j i<a &&
    allUp a (fun l => i=l || !(perm k j i=perm k j l)) else perm k j i=0)

def inversionCount (k j : ℕ) := sumUp (arity k j) fun i => sumUp (arity k j) fun l =>
  if i<l && perm k j l<perm k j i then 1 else 0
def magnitude (k j : ℕ) := 2^(level k j)*(fact (2*k)/fact (arity k j))
def negative (k j : ℕ) : Bool := decide ((level k j+inversionCount k j)%2=1)

/-- Port 4e+2s+i is endpoint i of comparison e, in coordinate s (row/column). -/
def owner (k j p : ℕ) := 2*endpoint k j (p/4) (p%2) + ((p/2)%2)
def target (k j owner : ℕ) := if owner%2=0 then owner+1 else 2*perm k j (owner/2)
def first (n : ℕ) (p : ℕ→Bool) := ((List.range n).filter p).headD n
def row (k j r : ℕ) : PermanentMod.Layout.Row :=
  let t := level k j
  if r<4*t then
    let o := owner k j r
    let nxt := first (4*t) fun l => r<l && owner k j l=o
    if nxt<4*t then (r,nxt,0)
    else (r,first (4*t) (fun l => decide (owner k j l=target k j o)),1+o%2)
  else
    let e := (r-4*t)/2
    let s := (r-4*t)%2
    (4*e+2*s,4*e+2*s+1,3+s)

/-- Each call carries one short record. Large integer job weights are
multiplied outside the frame, avoiding a unary header of factorial width. -/
def data (k j : ℕ) (ok : Bool) : List ℕ :=
  let t := if ok then level k j else 0
  [4*t,6*t,1,0,t] ++ (List.range (6*t)).flatMap fun i =>
    let r := row k j i
    [r.1,r.2.1,r.2.2]

def core (x : W) (j : ℕ) : W :=
  let k := Direct.prec x
  let b := 8*k+10
  let fields := data k j (valid k j)
  let a := Serial.header k (Serial.header 1 (Serial.header b (fields.flatMap (toWord b))))
  Serial.header a.length (a ++ tail x)

/-- Invalid codes use an empty CSP and have scalar weight zero. -/
def job (x : W) (p : ℕ) := p % codeCount (Direct.prec x)
def point (x : W) (p : ℕ) := p / codeCount (Direct.prec x)
def num (x : W) := if Direct.dim x<2 ∨ Direct.prec x=0 then 0 else (Direct.dim x+1)*codeCount (Direct.prec x)
def build (p : W×ℕ) := Program.build (core p.1 (job p.1 p.2), point p.1 p.2)
def weight (p : W×ℕ) : ℤ :=
  let k := Direct.prec p.1
  let j := job p.1 p.2
  if valid k j then
    let m : ℤ := magnitude k j
    (if negative k j then -m else m)*Program.weight (core p.1 j,point p.1 p.2) else 0
def finish (p : W×ℤ) := Program.finish (core p.1 0,p.2)

end PermanentMod.Uniform.Wire
