import Mathlib

/-! Unit-cost field operations for the H0 weighted evaluator. A bounded loop charges
each of its slots, including slots skipped by pivot or early-return branches. -/

namespace H4.Schedule

inductive Loop where
  | charge (operations : ℕ)
  | thenDo (first second : Loop)
  | repeat (iterations : ℕ) (body : Loop)

def Loop.ops : Loop → ℕ
  | .charge k => k
  | .thenDo a b => a.ops + b.ops
  | .repeat k a => k * a.ops

infixr:60 " ;; " => Loop.thenDo

/-- At each pivot: multiply the determinant accumulator, invert the pivot,
scale two rows, then use a subtraction and multiplication per cell update
on each side of the augmented matrix. -/
def elimination (n : ℕ) : Loop :=
  .repeat n (.charge 2 ;; .repeat n (.charge 2) ;;
    .repeat n (.repeat n (.charge 4)))

/-- Pad the chosen entries, build the dual matrix, and test/invert it in place.
Copies and assignments are storage actions, and padding adds at most n entries. -/
def basisTest (n : ℕ) : Loop :=
  .repeat n (.charge 1) ;; elimination n

def points (n : ℕ) : ℕ := 3^(n/2) * 2^(n%2)

/-- Loop tree for the mixed-radix language. An iterative counter implements
the same visits with a length-m buffer. -/
def ternaryLoop (tail : Loop) : ℕ → Loop
  | 0 => tail
  | m + 1 => .repeat 3 (ternaryLoop tail m)

theorem ternary_loop_ops (tail : Loop) (m : ℕ) :
    (ternaryLoop tail m).ops = 3^m * tail.ops := by
  induction m with
  | zero => simp [ternaryLoop]
  | succ m ih => simp only [ternaryLoop, Loop.ops, ih, pow_succ]; ring

def visitLoop (n : ℕ) (body : Loop) : Loop :=
  ternaryLoop (.repeat (2^(n%2)) body) (n/2)

theorem visit_loop_ops (n : ℕ) (body : Loop) :
    (visitLoop n body).ops = points n * body.ops := by
  simp [visitLoop, ternary_loop_ops, Loop.ops, points, Nat.mul_assoc]

/-- Two matrix-vector products, cofactor construction, elimination, and
accumulation. The mixed-radix update and bit unpacking are index operations. -/
def pointEval (n : ℕ) : Loop :=
  .repeat n (.repeat n (.charge 4)) ;;
  .repeat n (.repeat n (.charge 1) ;; .charge 1) ;;
  elimination n ;; .charge 2

/-- Stream the ternary words and the optional trailing bit. -/
def goodSample (n : ℕ) : Loop :=
  visitLoop n (pointEval n) ;; .charge 1

/-- Lagrange evaluation at zero. Each off-diagonal factor uses a difference,
an inversion and two multiplications. Each outer iteration adds one term. -/
def interpolation (samples : ℕ) : Loop :=
  .repeat samples (.repeat samples (.charge 4) ;; .charge 1)

/-- The test and sample counts apply even if the two loops are interleaved.
Charge interpolation also on the direct branch as a worst-case allowance. -/
def trial (n tests samples : ℕ) : Loop :=
  .repeat tests (basisTest n) ;;
  .repeat samples (goodSample n) ;;
  interpolation samples

def trialOps (n tests samples : ℕ) : ℕ := (trial n tests samples).ops

def repeatedOps (h n tests samples : ℕ) : ℕ :=
  (Loop.repeat h (trial n tests samples)).ops

/-- Number of evaluations, even when an evaluation returns a zero early. -/
def trialVisits (n samples : ℕ) := samples * (visitLoop n (.charge 1)).ops

theorem point_visits (n : ℕ) :
    (visitLoop n (.charge 1)).ops = 3^(n/2) * 2^(n%2) := by
  simp [visit_loop_ops, Loop.ops, points]

theorem trial_visits_eq (n samples : ℕ) :
    trialVisits n samples = samples * points n := by
  simp [trialVisits, visit_loop_ops, Loop.ops]

theorem trial_visits_le {n samples : ℕ} (hs : samples ≤ n/2+1) :
    trialVisits n samples ≤ (n/2+1)*points n := by
  rw [trial_visits_eq]
  exact Nat.mul_le_mul_right _ hs

theorem trial_ops_le {n tests samples : ℕ} (hn : 2 ≤ n)
    (ht : tests ≤ 2*(n/2)+1) (hs : samples ≤ 2*(n/2)+1) :
    trialOps n tests samples ≤ 64*(n/2+1)*n^3*(points n+1) := by
  have hhalf : 2*(n/2)+1 ≤ 2*(n/2+1) := by omega
  have hs' : samples ≤ 2*(n/2+1) := hs.trans hhalf
  have ht' : tests ≤ 2*(n/2+1) := ht.trans hhalf
  have hsn : samples ≤ n+1 := by omega
  have hquad : n^2 ≤ n^3 := by
    rw [show n^3 = n^2 * n by ring]
    exact Nat.le_mul_of_pos_right (n^2) (by omega)
  have hlin : n ≤ n^2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right n (by omega : 0 < n)
  have hnc : n ≤ n^3 := hlin.trans hquad
  have hone : 1 ≤ n^3 := (by omega : 1 ≤ n).trans hnc
  have hb : (basisTest n).ops ≤ 9*n^3 := by
    simp only [basisTest, elimination, Loop.ops]
    nlinarith
  have hp : (pointEval n).ops ≤ 16*n^3 := by
    simp only [pointEval, elimination, Loop.ops]
    nlinarith
  have hi : 4*samples+1 ≤ 7*n^3 := by nlinarith
  have bs := Nat.mul_le_mul ht' hb
  have ps := Nat.mul_le_mul_left (points n) hp
  have gs : (goodSample n).ops ≤ n^3*(16*points n+1) := by
    simp only [goodSample, Loop.ops, visit_loop_ops]
    calc
      points n * (pointEval n).ops + 1 ≤ points n * (16*n^3) + n^3 :=
        Nat.add_le_add ps hone
      _ = _ := by ring
  have gs' := Nat.mul_le_mul hs' gs
  have li : (interpolation samples).ops ≤ 2*(n/2+1)*(7*n^3) := by
    simp only [interpolation, Loop.ops]
    have hi' : samples * 4 + 1 ≤ 7*n^3 := by simpa [Nat.mul_comm] using hi
    exact Nat.mul_le_mul hs' hi'
  calc
    trialOps n tests samples ≤
        2*(n/2+1)*(9*n^3) + 2*(n/2+1)*(n^3*(16*points n+1)) +
          2*(n/2+1)*(7*n^3) := by
      simp only [trialOps, trial, Loop.ops]
      exact (Nat.add_le_add bs (Nat.add_le_add gs' li)).trans_eq (by ac_rfl)
    _ ≤ _ := by
      have he : 2*(n/2+1)*(9*n^3) + 2*(n/2+1)*(n^3*(16*points n+1)) +
          2*(n/2+1)*(7*n^3) = (n/2+1)*n^3*(32*points n+34) := by ring
      rw [he]
      calc
        (n/2+1)*n^3*(32*points n+34) ≤ (n/2+1)*n^3*(64*(points n+1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

theorem repeated_ops_le {h n tests samples : ℕ} (hn : 2 ≤ n)
    (ht : tests ≤ 2*(n/2)+1) (hs : samples ≤ 2*(n/2)+1) :
    repeatedOps h n tests samples ≤ h*(64*(n/2+1)*n^3*(points n+1)) :=
  Nat.mul_le_mul_left h (trial_ops_le hn ht hs)

/-- Trials may stop after different numbers of tests and good samples. -/
theorem sum_trial_ops_le {n h : ℕ} (hn : 2 ≤ n)
    (tests samples : Fin h → ℕ)
    (ht : ∀ j, tests j ≤ 2*(n/2)+1) (hs : ∀ j, samples j ≤ 2*(n/2)+1) :
    (∑ j, trialOps n (tests j) (samples j)) ≤ h*(64*(n/2+1)*n^3*(points n+1)) := by
  calc
    _ ≤ ∑ _j : Fin h, 64*(n/2+1)*n^3*(points n+1) :=
      Finset.sum_le_sum (fun j _ => trial_ops_le hn (ht j) (hs j))
    _ = _ := by simp

/-- Hold the weight matrix, two interpolation arrays, and scalar control state
across candidate tests. Inversion uses padded, dual and inverse matrices.
Point evaluation keeps padded and inverse matrices, a work matrix, and
five length-n arrays (digits, z, x, Ax, and kept column indices). -/
def residentCells (n : ℕ) := n^2 + 2*(2*(n/2)+1) + 16

def testCells (n : ℕ) := 3*n^2

def pointCells (n : ℕ) := 3*n^2 + 5*n

def trialCells (n : ℕ) :=
  residentCells n + max (testCells n) (pointCells n)

/-- A sequential restart deallocates each trial's scratch before the next one. -/
def repeatedCells (h n : ℕ) :=
  if h = 0 then 0 else trialCells n

theorem trial_cells_le {n : ℕ} (hn : 2 ≤ n) : trialCells n ≤ 32*n^2 := by
  have hlin : n ≤ n^2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right n (by omega : 0 < n)
  have hquad : 2*n ≤ n^2 := by
    simpa [pow_two, Nat.mul_comm n 2] using Nat.mul_le_mul_left n hn
  have hnodes : 2*(n/2)+1 ≤ n+1 := by omega
  simp only [trialCells, residentCells, testCells, pointCells]
  rw [max_eq_right (Nat.le_add_right _ _)]
  nlinarith

theorem repeated_cells_le {h n : ℕ} (hn : 2 ≤ n) :
    repeatedCells h n ≤ 32*n^2 := by
  by_cases hh : h = 0
  · simp [repeatedCells, hh]
  · simpa [repeatedCells, hh] using trial_cells_le hn

end H4.Schedule
