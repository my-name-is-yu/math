import BlockAlgebra

open PolyMul PolyBlock

namespace PolyNet

structure XorNet (inputs outputs : Nat) where
  gates : List (Nat × Nat)
  result : List Nat

def fill (combine : α → α → α) (zero : α) : List (Nat × Nat) → List α → List α
  | [], signals => signals
  | (a, b) :: rest, signals =>
    fill combine zero rest (signals ++ [combine (signals.getD a zero) (signals.getD b zero)])

def validGates : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (a,b) :: rest, i => decide (a<i ∧ b<i) && validGates rest (i+1)

def XorNet.valid (net : XorNet p q) : Bool :=
  validGates net.gates p && decide (net.result.length = q) &&
    net.result.all (fun i => decide (i < p + net.gates.length))

def XorNet.eval (net : XorNet p q) (inputs : Fin p → Bool) (out : Fin q) : Bool :=
  let signals := fill Bool.xor false net.gates ((List.finRange p).map inputs)
  signals.getD (net.result.getD out.val 0) false

def XorNet.mask (net : XorNet p q) (out : Fin q) : Nat :=
  let signals := fill (· ^^^ ·) 0 net.gates ((List.finRange p).map (fun i => 2^i.val))
  signals.getD (net.result.getD out.val 0) 0

def dot (inputs : Fin p → Bool) (mask : Nat) : Bool :=
  lin (fun i => mask.testBit i.val) inputs

theorem sum_false (xs : List α) : xorSum xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [xorSum, ih, Bool.false_xor]

private theorem dot_zero (x : Fin p → Bool) : dot x 0 = false := by
  unfold dot lin
  simp only [Nat.zero_testBit, Bool.false_and, sum_false]

private theorem dot_xor (x : Fin p → Bool) (a b : Nat) :
    dot x (a ^^^ b) = (dot x a ^^ dot x b) := by
  simp only [dot, lin, Nat.testBit_xor, Bool.and_xor_distrib_right, sum_xor]

private theorem sum_pick (x : Fin p → Bool) (i : Fin p) :
    xorSum (List.finRange p) (fun j => decide (i.val=j.val) && x j) = x i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    rw [List.finRange_succ, xorSum, sum_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h (j : Fin p) : ¬ (0 : Nat) = (Fin.succ j).val := by simp
      simp only [Fin.val_zero, h, decide_false, Bool.false_and,
        sum_false, decide_true, Bool.true_and, Bool.xor_false]
    · simp only [Fin.val_succ, Fin.val_zero, Nat.succ_ne_zero, decide_false, Bool.false_and,
        Bool.false_xor, Nat.add_right_cancel_iff]
      exact ih (fun j => x (Fin.succ j)) j

private theorem dot_input (x : Fin p → Bool) (i : Fin p) : dot x (2^i.val) = x i := by
  simp only [dot, lin, Nat.testBit_two_pow]
  exact sum_pick x i

private theorem lookup (x : Fin p → Bool) (nodes : List Nat) (i : Nat) :
    (nodes.map (dot x)).getD i false = dot x (nodes.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases nodes[i]? <;> simp only [Option.map, Option.getD, dot_zero]

private theorem evaluate_fill (x : Fin p → Bool) (gates : List (Nat × Nat)) (nodes : List Nat) :
    (fill (· ^^^ ·) 0 gates nodes).map (dot x) =
      fill Bool.xor false gates (nodes.map (dot x)) := by
  induction gates generalizing nodes with
  | nil => rfl
  | cons g gates ih =>
    rcases g with ⟨a,b⟩
    simp only [fill, ih, List.map_append, List.map_cons, List.map_nil, dot_xor, lookup]

theorem XorNet.eval_eq_dot (net : XorNet p q) (x : Fin p → Bool) (out : Fin q) :
    net.eval x out = dot x (net.mask out) := by
  have source : ((List.finRange p).map (fun i => 2^i.val)).map (dot x) =
      (List.finRange p).map x := by
    rw [List.map_map]
    congr 1
    funext i
    exact dot_input x i
  have equality := evaluate_fill x net.gates ((List.finRange p).map (fun i => 2^i.val))
  rw [source] at equality
  unfold XorNet.eval XorNet.mask
  rw [← equality, lookup]

theorem XorNet.eval_eq (net : XorNet p q) (f : Fin q → Fin p → Bool)
    (check : ∀ o i, (net.mask o).testBit i.val = f o i) (x : Fin p → Bool) (o : Fin q) :
    net.eval x o = lin (f o) x := by
  rw [net.eval_eq_dot]
  simp only [dot, lin, check]

private def split (delimiter : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match split delimiter cs with
    | [] => [[c]]
    | f :: fs => if c == delimiter then [] :: f :: fs else (c :: f) :: fs

private def digits (field : List Char) : Nat :=
  field.foldl (fun n c => 10*n + (c.toNat - '0'.toNat)) 0

def parseNet (p q : Nat) (source : String) : XorNet p q :=
  let rows := (split '\n' source.toList).filterMap fun line =>
    if line.isEmpty then none else some ((split ' ' line).map digits)
  let gates := rows.getD 0 [] |>.getD 1 0
  let tail := rows.drop 1
  ⟨(tail.take gates).filterMap (fun row => match row with | [a, b] => some (a, b) | _ => none),
    (tail.drop gates).filterMap (fun row => match row with | [a] => some a | _ => none)⟩

end PolyNet
