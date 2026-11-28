import Lean

namespace WTensor

def determinantExpansion [Zero R] [OfNat R 1] [Add R] [Mul R] [Neg R]
    (terms : List (Bool × List (ι × ι))) (matrix : ι → ι → R) : R :=
  match terms with
  | [] => 0
  | (negative, positions) :: rest =>
    let product := (positions.map fun (i, j) => matrix i j).foldr (· * ·) 1
    (if negative then -product else product) + determinantExpansion rest matrix

theorem specialize_fold_product {R S I : Type} [OfNat R 1] [OfNat S 1] [Mul R] [Mul S]
    (evaluate : R → S) (map_one : evaluate 1 = 1)
    (map_mul : ∀ x y, evaluate (x * y) = evaluate x * evaluate y)
    (positions : List I) (entry : I → R) :
    evaluate ((positions.map entry).foldr (· * ·) 1) =
      (positions.map fun i => evaluate (entry i)).foldr (· * ·) 1 := by
  induction positions with
  | nil => exact map_one
  | cons head rest ih =>
    simp only [List.map_cons, List.foldr_cons, map_mul, ih]

theorem specialize_determinant {R S ι : Type} [Zero R] [Zero S]
    [OfNat R 1] [OfNat S 1] [Add R] [Add S] [Mul R] [Mul S] [Neg R] [Neg S]
    (evaluate : R → S) (map_zero : evaluate 0 = 0) (map_one : evaluate 1 = 1)
    (map_add : ∀ x y, evaluate (x + y) = evaluate x + evaluate y)
    (map_mul : ∀ x y, evaluate (x * y) = evaluate x * evaluate y)
    (map_neg : ∀ x, evaluate (-x) = -evaluate x)
    (terms : List (Bool × List (ι × ι))) (matrix : ι → ι → R) :
    evaluate (determinantExpansion terms matrix) =
      determinantExpansion terms (fun i j => evaluate (matrix i j)) := by
  induction terms with
  | nil => exact map_zero
  | cons a rest ih =>
    obtain ⟨negative, positions⟩ := a
    cases negative <;>
      simp only [determinantExpansion, Bool.false_eq_true, ↓reduceIte, map_add, map_neg,
        specialize_fold_product evaluate map_one map_mul, ih]

/-- Nonzero specialization of a Leibniz determinant certifies nonvanishing before
    evaluation. The evaluation map can be the residue map of a local ring. -/
theorem determinant_nonzero_before_specialization {R S ι : Type} [Zero R] [Zero S]
    [OfNat R 1] [OfNat S 1] [Add R] [Add S] [Mul R] [Mul S] [Neg R] [Neg S]
    (evaluate : R → S) (map_zero : evaluate 0 = 0) (map_one : evaluate 1 = 1)
    (map_add : ∀ x y, evaluate (x + y) = evaluate x + evaluate y)
    (map_mul : ∀ x y, evaluate (x * y) = evaluate x * evaluate y)
    (map_neg : ∀ x, evaluate (-x) = -evaluate x)
    (terms : List (Bool × List (ι × ι))) (matrix : ι → ι → R)
    (nonzero : determinantExpansion terms (fun i j => evaluate (matrix i j)) ≠ 0) :
    determinantExpansion terms matrix ≠ 0 := by
  intro h
  apply nonzero
  rw [← specialize_determinant evaluate map_zero map_one map_add map_mul map_neg, h, map_zero]

def signedPermutations (size : Nat) : List (Bool × List (Nat × Nat)) :=
  let rec select (row : Nat) (cols : List Nat) : List (Bool × List (Nat × Nat)) :=
    match row with
    | 0 => [(false, [])]
    | n + 1 => cols.zipIdx.flatMap fun (col, pos) =>
        (select n (cols.eraseIdx pos)).map fun (sign, pairs) =>
          (xor (pos % 2 == 1) sign, (size - (n + 1), col) :: pairs)
  select size (List.range size)

def basicWithIdentity2 (g : Int) : Nat → Nat → Int
  | 0, 0 | 1, 1 => g
  | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1
  | _, _ => 0

/-- The specialized four-by-four block B ⊗ I₂, with symbolic upper-left entry. -/
theorem specialized_u_extra_det (g : Int) :
    determinantExpansion (signedPermutations 4) (basicWithIdentity2 g) = 1 := by
  simp [signedPermutations, signedPermutations.select, determinantExpansion,
    basicWithIdentity2, List.range, List.range.loop, List.zipIdx]

#print axioms determinant_nonzero_before_specialization
#print axioms specialized_u_extra_det

end WTensor
