import Lean

namespace PolyMul

-- Bool with xor and and is F₂.
def xorSum (xs : List α) (f : α → Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => f x ^^ xorSum rest f

private theorem sum_xor (xs : List α) (f g : α → Bool) :
    xorSum xs (fun i => f i ^^ g i) = (xorSum xs f ^^ xorSum xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorSum, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (g x)]

private theorem and_sum (xs : List α) (c : Bool) (f : α → Bool) :
    (c && xorSum xs f) = xorSum xs (fun i => c && f i) := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih => simp only [xorSum, Bool.and_xor_distrib_left, ih]

private theorem sum_and (xs : List α) (c : Bool) (f : α → Bool) :
    (xorSum xs f && c) = xorSum xs (fun i => f i && c) := by
  simpa only [Bool.and_comm c] using and_sum xs c f

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Bool) :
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

private def nist8Terms : List SeedTerm :=
  ((include_str "nist8.txt").splitOn "\n").drop 1 |>.filterMap fun row =>
    match row.splitOn " " with
    | [left, right, output] => some ⟨left.toList, right.toList, output.toList⟩
    | _ => none

private def atBit (bits : List Char) (i : Nat) : Bool :=
  bits.getD i '0' == '1'

theorem nist8_product_count : nist8Terms.length = 26 := by native_decide

private theorem nist8_coefficients : ∀ (degree : Fin 15) (i j : Fin 8),
    coefficient nist8Terms (fun t i => atBit t.left i.val) (fun t j => atBit t.right j.val)
      (fun t d => atBit t.output d) degree.val i j = decide (i.val + j.val = degree.val) := by
  native_decide

theorem nist8_correct (a b : Fin 8 → Bool) (degree : Fin 15) :
    evaluate nist8Terms (fun t i => atBit t.left i.val) (fun t j => atBit t.right j.val)
      (fun t d => atBit t.output d) a b degree.val = convolution a b degree.val := by
  apply correct_of_coefficients
  intro d hd i j
  exact nist8_coefficients ⟨d, hd⟩ i j
  exact degree.isLt

end PolyMul
