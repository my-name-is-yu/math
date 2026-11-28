import Std

/-! Rigidity of the equality case for two four-valued observations.
Inputs are their sixteen cell counts. Circuit simulation is a separate step. -/

namespace Mul5.FourCells

def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide +revert

private theorem rigid (f : Fin 4 → Int) (v : Int) (lo : ∀ i, v ≤ f i)
    (s : sum4 f = 4*v) (i : Fin 4) : f i = v := by
  have h0 := lo 0
  have h1 := lo 1
  have h2 := lo 2
  have h3 := lo 3
  unfold sum4 at s
  rcases four i with rfl | rfl | rfl | rfl <;> omega

/-- If all sixteen symmetric differences have at least 6m points on a
16m-point universe, then each joint fiber has exactly m points. -/
theorem joint_uniform (z : Fin 4 → Fin 4 → Int) (m : Int)
    (size : sum4 (fun i => sum4 (z i)) = 16*m)
    (distance : ∀ i j, 6*m ≤ sum4 (z i) + sum4 (fun a => z a j) - 2*z i j)
    (i j : Fin 4) : z i j = m := by
  let r (a : Fin 4) := sum4 (z a)
  let c (b : Fin 4) := sum4 (fun a => z a b)
  have sr : sum4 r = 16*m := size
  have sc : sum4 c = 16*m := by
    simp only [sum4,c] at size ⊢
    omega
  change ∀ a b, 6*m ≤ r a + c b - 2*z a b at distance
  have rows (a : Fin 4) : 4*m ≤ r a := by
    have h0 := distance a 0
    have h1 := distance a 1
    have h2 := distance a 2
    have h3 := distance a 3
    have er : r a = z a 0 + z a 1 + z a 2 + z a 3 := rfl
    unfold sum4 at sc
    omega
  have cols (b : Fin 4) : 4*m ≤ c b := by
    have h0 := distance 0 b
    have h1 := distance 1 b
    have h2 := distance 2 b
    have h3 := distance 3 b
    have ec : c b = z 0 b + z 1 b + z 2 b + z 3 b := rfl
    unfold sum4 at sr
    omega
  have rex a := rigid r (4*m) rows (by omega) a
  have cex b := rigid c (4*m) cols (by omega) b
  have lo (b : Fin 4) : -m ≤ -z i b := by
    have h := distance i b
    rw [rex, cex] at h
    omega
  have sum : sum4 (fun b => -z i b) = 4*(-m) := by
    have h := rex i
    change sum4 (z i) = 4*m at h
    simp only [sum4] at h ⊢
    omega
  have h := rigid (fun b => -z i b) (-m) lo sum j
  omega

#print axioms joint_uniform

end Mul5.FourCells

namespace Mul5.FourCells

/-- The degree-two coefficient word w describes the 5 by 5 Hankel matrix
with (i,j)-entry w[i+j]. Count image vectors of that matrix directly. -/
def hankelRows (w : Nat) : List Nat :=
  [w % 32, (w / 2) % 32, (w / 4) % 32, (w / 8) % 32, (w / 16) % 32]

/-- Extend the image by each row, capping the span once it has exceeded four. -/
def extendImage (xs : List Nat) (v : Nat) : List Nat :=
  if xs.length > 4 || xs.contains v then xs else xs ++ xs.map (· ^^^ v)

def rankFourTarget : List Nat :=
  (List.range 512).filter fun w => ((hankelRows w).foldl extendImage [0]).length == 4

def words : List Nat := [2,3,128,170,219,255,257,341,365,384,438,510]

theorem hankel_census : rankFourTarget = words := by decide +kernel

def pairSums : List Nat :=
  words.flatMap fun u => (words.filter (u < ·)).map (u ^^^ ·)

/-- Each possible difference identifies at most one unordered pair. -/
theorem distinct_differences : pairSums.length = 66 ∧ pairSums.Nodup := by decide +kernel

#print axioms hankel_census
#print axioms distinct_differences

end Mul5.FourCells
