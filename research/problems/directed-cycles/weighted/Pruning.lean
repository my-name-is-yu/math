import Mathlib

/-! Evaluation-point pruning in coordinates grouped into disjoint blocks. -/
namespace B5.Pruning
open scoped BigOperators

variable {s d n : ℕ} (b : Fin s → ℕ)
abbrev Cube (k : ℕ) := Fin k → Bool
abbrev Blocks (d : ℕ) := Cube d × ((j : Fin s) → Cube (b j))
def Allowed (x : Blocks b d) : Prop := ∀ j, x.2 j ≠ fun _ => false

instance (x : Blocks b d) : Decidable (Allowed b x) := by unfold Allowed; infer_instance

private def allowedEquiv : {x : Blocks b d // Allowed b x} ≃
    Cube d × ((j : Fin s) → {v : Cube (b j) // v ≠ fun _ => false}) where
  toFun x := (x.1.1, fun j => ⟨x.1.2 j, x.2 j⟩)
  invFun x := ⟨(x.1, fun j => (x.2 j).1), fun j => (x.2 j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of evaluations after pruning, including blocks of size zero. -/
theorem allowed_card :
    Nat.card {x : Blocks b d // Allowed b x} = 2^d * ∏ j, (2^(b j) - 1) := by
  classical
  rw [Nat.card_congr (allowedEquiv b)]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_subtype_compl, Cube]

/-- An arbitrary coordinate reindexing; the vanishing test is only needed on discarded points. -/
theorem restrict_sum {R : Type*} [AddCommMonoid R] (e : Cube n ≃ Blocks b d)
    (g : Cube n → R)
    (h : ∀ z j, (e z).2 j = (fun _ => false) → g z = 0) :
    ∑ z, g z = ∑ x : {x : Blocks b d // Allowed b x}, g (e.symm x.val) := by
  classical
  calc
    _ = ∑ x, g (e.symm x) := (e.symm.sum_comp g).symm
    _ = _ := by
      rw [← Finset.sum_subtype (Finset.univ.filter (Allowed b)) (by simp) (fun x => g (e.symm x))]
      symm
      apply Finset.sum_filter_of_ne
      intro x hx hn j hj
      exact hn (h (e.symm x) j (by simpa using hj))

/-- A partition of the actual coordinate indices induces the block layout. -/
def layout (q : Fin n ≃ Fin d ⊕ (Σ j : Fin s, Fin (b j))) : Cube n ≃ Blocks b d where
  toFun z := (fun h => z (q.symm (.inl h)), fun j k => z (q.symm (.inr ⟨j,k⟩)))
  invFun x i := (q i).elim x.1 (fun t => x.2 t.1 t.2)
  left_inv z := by
    funext i
    obtain ⟨v,rfl⟩ := q.symm.surjective i
    cases v <;> simp
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp

theorem layout_card (q : Fin n ≃ Fin d ⊕ (Σ j : Fin s, Fin (b j))) :
    Nat.card {x : Blocks b d // Allowed b x} =
      2^(n - ∑ j, b j) * ∏ j, (2^(b j) - 1) := by
  have h : n = d + ∑ j, b j := by simpa using Fintype.card_congr q
  rw [allowed_card, h, Nat.add_sub_cancel]

/-- Vanishing of the rooted cofactor at a pair of zero coordinates. -/
theorem cofactor_zero {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (x : V → R) (r i : V) (hi : i ≠ r)
    (hx : x i = 0) (hy : (A.mulVec x) i = 0) :
    let L := Matrix.diagonal (A.mulVec x) - A * Matrix.diagonal x
    (L.submatrix (fun v : {v // v ≠ r} => v.val) (fun v : {v // v ≠ r} => v.val)).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨i,hi⟩
  intro j
  by_cases hj : j.val = i
  · simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal, hj, hx, hy]
  · simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal, hj, hx]

example : Nat.card {x : Blocks (fun _ : Fin 2 => 2) 1 // Allowed _ x} = 18 := by
  rw [allowed_card]
  decide

#print axioms allowed_card
#print axioms layout_card
#print axioms restrict_sum
#print axioms cofactor_zero
end B5.Pruning
