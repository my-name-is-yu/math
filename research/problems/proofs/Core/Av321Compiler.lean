import Core.AvoidanceClasses
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace Av321Compiler
open Finset Equiv AvoidanceClasses
noncomputable section
open Classical
variable {R : Type*} [CommRing R]

/-- Operations in order of application. A two-site operation reads the site
with the given zero-based address and its successor. -/
inductive Op (R : Type*) where
  | two (slot : ℕ) (a b c d : R)
  | diag (entry : ℕ → R)

def adjacent (i : ℕ) : List (Op R) :=
  [.two i (-1) 0 0 1, .two i 1 1 0 1, .two i 1 0 (-1) 1, .two i 1 1 0 1]

def route (x y : ℕ) := ((List.range (y-x-1)).map (fun j => x+1+j)).reverse

def exclude (x y : ℕ) : List (Op R) :=
  let r := route x y
  (r.flatMap adjacent) ++ [.two x 0 1 1 0, .two x 0 1 1 0] ++ (r.reverse.flatMap adjacent)

def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun k => (i*n+j,k*n+j)

def preparation (n : ℕ) := (List.range n).flatMap fun i =>
  (List.range (n-1)).map fun j => i*n+j

def program {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : List (Op R) :=
  let p := preparation n
  let e := fun s => if h : s/n < n ∧ s%n < n then A ⟨_,h.1⟩ ⟨_,h.2⟩ else 0
  p.map (fun i => .two i 1 0 1 1) ++ [.diag e] ++
    (pairs n).flatMap (fun xy => exclude xy.1 xy.2) ++
    p.reverse.map (fun i => .two i 1 1 0 1)

def Op.entry : Op R → ℕ → ℕ → R
  | .diag e, i,j => if i=j then e i else 0
  | .two s a b c d, i,j =>
    if i=s then (if j=s then a else if j=s+1 then b else 0)
    else if i=s+1 then (if j=s then c else if j=s+1 then d else 0)
    else if i=j then 1 else 0

def holes (n : ℕ) := (List.range (n*n)).filter fun i => i%n != 0

def boardSize {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :=
  (holes n).length + (program A).length*(n*n+1)

/-- Row and column addresses share a time/slot key for every wire. Boundary
holes are enumerated in increasing slot order. -/
def rowKey (w : ℕ) (hs : List ℕ) (r : ℕ) :=
  if r < hs.length then hs[r]?.getD 0 else r-hs.length+w

def colKey (w T : ℕ) (hs : List ℕ) (c : ℕ) :=
  if c<T*(w+1) then c else T*(w+1) + hs[c-T*(w+1)]?.getD 0

def keyedEntry (w : ℕ) (p : List (Op R)) (r c : ℕ) : R :=
  if r=c then 1 else
    if r/(w+1)=c/(w+1)+1 ∧ r%(w+1)<w ∧ c%(w+1)<w then
      (p[c/(w+1)]?).elim 0 fun g => g.entry (r%(w+1)) (c%(w+1))
    else 0

def board {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (boardSize A)) (Fin (boardSize A)) R := fun r c =>
  keyedEntry (n*n) (program A) (rowKey (n*n) (holes n) r.val)
    (colKey (n*n) (program A).length (holes n) c.val)

abbrev av (m : ℕ) := avoids (@Fin.revPerm 3) m

def Target {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  A.permanent = perC (av _) (board A) ∧
  A.permanent = detC (av _) (twist (board A))

theorem twist_twice {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    twist (twist A) = A := by
  ext i j
  simp only [twist, ← mul_assoc, ← mul_pow]
  simp

theorem target_of_per {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (h : A.permanent = perC (av _) (board A)) : Target A :=
  ⟨h, by rw [det_as_per321, twist_twice]; exact h⟩

end
end Av321Compiler
