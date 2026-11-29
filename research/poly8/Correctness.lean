import Lean

namespace PolyMul

-- Bool with xor and and is F₂.
def xorSum (xs : List α) (f : α → Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => f x ^^ xorSum rest f

theorem sum_xor (xs : List α) (f g : α → Bool) :
    xorSum xs (fun i => f i ^^ g i) = (xorSum xs f ^^ xorSum xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorSum, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (g x)]

theorem and_sum (xs : List α) (c : Bool) (f : α → Bool) :
    (c && xorSum xs f) = xorSum xs (fun i => c && f i) := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih => simp only [xorSum, Bool.and_xor_distrib_left, ih]

theorem sum_and (xs : List α) (c : Bool) (f : α → Bool) :
    (xorSum xs f && c) = xorSum xs (fun i => f i && c) := by
  simpa only [Bool.and_comm c] using and_sum xs c f

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Bool) :
    xorSum xs (fun i => xorSum ys (f i)) =
      xorSum ys (fun j => xorSum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [xorSum]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change false = (false ^^ xorSum ys (fun _ => false))
      rw [Bool.false_xor, ← ih]
  | cons x xs ih =>
    simp only [xorSum, ih, sum_xor]

def coefficient (terms : List τ) (left right : τ → Fin n → Bool)
    (output : τ → Nat → Bool) (degree : Nat) (i j : Fin n) : Bool :=
  xorSum terms (fun t => output t degree && left t i && right t j)

def evaluate (terms : List τ) (left right : τ → Fin n → Bool)
    (output : τ → Nat → Bool) (a b : Fin n → Bool) (degree : Nat) : Bool :=
  xorSum terms (fun t =>
    output t degree && (xorSum (List.finRange n) (fun i => left t i && a i) &&
      xorSum (List.finRange n) (fun j => right t j && b j)))

def convolution (a b : Fin n → Bool) (degree : Nat) : Bool :=
  xorSum (List.finRange n) (fun i =>
    xorSum (List.finRange n) (fun j => decide (i.val + j.val = degree) && a i && b j))

private theorem expand (terms : List τ) (left right : τ → Fin n → Bool)
    (output : τ → Nat → Bool) (a b : Fin n → Bool) (degree : Nat) :
    evaluate terms left right output a b degree =
      xorSum (List.finRange n) (fun i =>
        xorSum (List.finRange n) (fun j => coefficient terms left right output degree i j &&
          a i && b j)) := by
  unfold evaluate coefficient
  have expandTerm (t : τ) :
      (output t degree && (xorSum (List.finRange n) (fun i => left t i && a i) &&
        xorSum (List.finRange n) (fun j => right t j && b j))) =
      xorSum (List.finRange n) (fun i =>
        xorSum (List.finRange n) (fun j =>
          output t degree && ((left t i && a i) && (right t j && b j)))) := by
    rw [sum_and, and_sum]
    congr 1
    funext i
    rw [and_sum, and_sum]
  simp only [expandTerm]
  rw [sum_swap]
  congr 1
  funext i
  rw [sum_swap]
  congr 1
  funext j
  rw [sum_and, sum_and]
  congr 1
  funext t
  cases output t degree <;> cases left t i <;> cases right t j <;> cases a i <;> cases b j <;> rfl

theorem correct_of_coefficients (terms : List τ) (left right : τ → Fin n → Bool)
    (output : τ → Nat → Bool)
    (coefficients : ∀ degree, degree < 2*n-1 → ∀ i j,
      coefficient terms left right output degree i j = decide (i.val + j.val = degree))
    (a b : Fin n → Bool) (degree : Nat) (inRange : degree < 2*n-1) :
    evaluate terms left right output a b degree = convolution a b degree := by
  rw [expand]
  simp only [convolution, coefficients degree inRange]

end PolyMul

namespace PolyMul

private structure SeedTerm where
  left : List Char
  right : List Char
  output : List Char

-- Structural recursion keeps the parser reducible by the Lean kernel.
private def splitChars (delimiter : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: tail =>
    match splitChars delimiter tail with
    | [] => [[c]]
    | field :: fields =>
      if c == delimiter then [] :: field :: fields else (c :: field) :: fields

private def parseTerms (source : String) : List SeedTerm :=
  (splitChars '\n' source.toList).drop 1 |>.filterMap fun row =>
    match splitChars ' ' row with
    | [left, right, output] => some ⟨left, right, output⟩
    | _ => none

private def nist6Terms : List SeedTerm := parseTerms (include_str "nist6.txt")
private def nist7Terms : List SeedTerm := parseTerms (include_str "nist7.txt")
private def nist8Terms : List SeedTerm := parseTerms (include_str "nist8.txt")

private def atBit (bits : List Char) (i : Nat) : Bool :=
  bits.getD i '0' == '1'

/-- One coefficient of a specified triple in the checked seven-term input table. -/
def nist7SlotCoefficient (slot i j k : Nat) : Bool :=
  match nist7Terms[slot]? with
  | none => false
  | some t => atBit t.left i && atBit t.right j && atBit t.output k

private def seedLeft (t : SeedTerm) (i : Fin n) := atBit t.left i.val
private def seedRight (t : SeedTerm) (j : Fin n) := atBit t.right j.val
private def seedOutput (t : SeedTerm) (d : Nat) := atBit t.output d

private theorem checked_seed_correct (terms : List SeedTerm)
    (check : ∀ (degree : Fin (2*n-1)) (i j : Fin n),
      coefficient terms seedLeft seedRight seedOutput degree.val i j =
        decide (i.val + j.val = degree.val))
    (a b : Fin n → Bool) (degree : Fin (2*n-1)) :
    evaluate terms seedLeft seedRight seedOutput a b degree.val = convolution a b degree.val :=
  correct_of_coefficients terms seedLeft seedRight seedOutput
    (fun d hd i j => check ⟨d, hd⟩ i j) a b degree.val degree.isLt

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem nist6_product_count : nist6Terms.length = 17 := by decide
theorem nist7_product_count : nist7Terms.length = 22 := by decide
theorem nist8_product_count : nist8Terms.length = 26 := by decide

theorem nist6_correct (a b : Fin 6 → Bool) (degree : Fin 11) :
    evaluate nist6Terms seedLeft seedRight seedOutput a b degree.val = convolution a b degree.val :=
  checked_seed_correct nist6Terms (by decide) a b degree

theorem nist7_correct (a b : Fin 7 → Bool) (degree : Fin 13) :
    evaluate nist7Terms seedLeft seedRight seedOutput a b degree.val = convolution a b degree.val :=
  checked_seed_correct nist7Terms (by decide) a b degree

theorem nist8_correct (a b : Fin 8 → Bool) (degree : Fin 15) :
    evaluate nist8Terms seedLeft seedRight seedOutput a b degree.val = convolution a b degree.val :=
  checked_seed_correct nist8Terms (by decide) a b degree

end PolyMul

#print axioms PolyMul.correct_of_coefficients
#print axioms PolyMul.nist6_product_count
#print axioms PolyMul.nist7_product_count
#print axioms PolyMul.nist8_product_count
#print axioms PolyMul.nist6_correct
#print axioms PolyMul.nist7_correct
#print axioms PolyMul.nist8_correct
