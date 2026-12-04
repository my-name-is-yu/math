import Core.QLineNonroot

/-! Private leaves realize a unary activity without increasing the support degree of the board. -/

namespace QLineLeaf
open Finset
open Classical

noncomputable section

variable {V : Type} [Fintype V] {m l : ℕ}

/-- The extended vertices are the original vertices plus one independent leaf per pin. -/
def left (u : Fin m → V) (pins : Fin l → V) : Fin (m + l) → V ⊕ Fin l :=
  fun e => Sum.elim (fun i => .inl (u i)) (fun j => .inl (pins j)) (finSumFinEquiv.symm e)

def right (v : Fin m → V) : Fin (m + l) → V ⊕ Fin l :=
  fun e => Sum.elim (fun i => .inl (v i)) Sum.inr (finSumFinEquiv.symm e)

omit [Fintype V] in
private theorem violations_split (u v : Fin m → V) (pins : Fin l → V)
    (x : V → Bool) (y : Fin l → Bool) :
    QLineReduction.violations (left u pins) (right v) (Sum.elim x y) =
      QLineReduction.violations u v x +
        ∑ j, if x (pins j) && y j then 1 else 0 := by
  simp only [QLineReduction.violations, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← (finSumFinEquiv : Fin m ⊕ Fin l ≃ Fin (m + l)).sum_comp]
  simp only [Fintype.sum_sum_type, left, right, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]
  rfl

abbrev order (V : Type) [Fintype V] (m l : ℕ) :=
  QLineBoard.Orders.side (k := QLineGraph.k (V := V ⊕ Fin l) (m + l))

def query (K : Type*) [Zero K] [One K] (u v : Fin m → V) (pins : Fin l → V) :
    Matrix (Fin (order V m l)) (Fin (order V m l)) K :=
  (QLineGraph.orders (left u pins) (right v)).board K

def offset (u v : Fin m → V) (pins : Fin l → V) : ℕ :=
  QLineNonroot.baseline (left u pins) (right v)

theorem query_size (u v : Fin m → V) (pins : Fin l → V) :
    order V m l = (8 * (m + l) + 3) * (Fintype.card V + l) := by
  simpa [Fintype.card_sum] using QLineGraph.size (left u pins) (right v)

theorem query_sparse (K : Type*) [Zero K] [One K] (u v : Fin m → V) (pins : Fin l → V) :
    (∀ i j, query K u v pins i j = 0 ∨ query K u v pins i j = 1) ∧
    (∀ i, (univ.filter fun j => query K u v pins i j ≠ 0).card ≤ 2) ∧
    (∀ j, (univ.filter fun i => query K u v pins i j ≠ 0).card ≤ 2) :=
  QLineNonroot.board_sparse K (left u pins) (right v)

variable {K : Type*} [Field K] [CharZero K]

def activity (q : K) : K := (1 + q ^ 2) / 2

private theorem one_leaf (q : K) (b : Bool) :
    (∑ y : Bool, (q ^ 2) ^ (if b && y then (1 : ℕ) else 0)) =
      2 * activity q ^ b.toNat := by
  cases b
  · simp
  · simp [activity]
    ring

omit [Fintype V] in
private theorem leaf_sum (q : K) (pins : Fin l → V) (x : V → Bool) :
    (∑ y : Fin l → Bool, (q ^ 2) ^ (∑ j, if x (pins j) && y j then 1 else 0)) =
      (2 : K) ^ l * activity q ^ (∑ j, (x (pins j)).toNat) := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun j (y : Bool) =>
    (q ^ 2) ^ (if x (pins j) && y then (1 : ℕ) else 0))]
  simp_rw [one_leaf, Finset.prod_mul_distrib]
  simp

theorem query_eq (u v : Fin m → V) (pins : Fin l → V) (q : K) :
    Cumulant.D q (QLineNonroot.precedence _) (query K u v pins) =
      (q ^ offset u v pins * (2 : K) ^ l) *
        ∑ x : V → Bool, (q ^ 2) ^ (QLineReduction.violations u v x) *
          activity q ^ (∑ j, (x (pins j)).toNat) := by
  let : DecidableEq (V ⊕ Fin l) := Classical.decEq _
  calc
    _ = q ^ offset u v pins *
          ∑ z : V ⊕ Fin l → Bool, (q ^ 2) ^ QLineReduction.violations (left u pins) (right v) z :=
      QLineNonroot.D_eq (left u pins) (right v) q
    _ = _ := ?_
  let e := Equiv.sumArrowEquivProdArrow V (Fin l) Bool
  rw [← e.symm.sum_comp (fun z : V ⊕ Fin l → Bool =>
    (q ^ 2) ^ QLineReduction.violations (left u pins) (right v) z)]
  rw [Fintype.sum_prod_type]
  have h (x : V → Bool) (y : Fin l → Bool) :
      e.symm (x, y) = Sum.elim x y := rfl
  simp_rw [h, violations_split, pow_add]
  have inner (x : V → Bool) :
      (∑ y : Fin l → Bool, (q ^ 2) ^ QLineReduction.violations u v x *
        (q ^ 2) ^ (∑ j, if x (pins j) && y j then 1 else 0)) =
      (q ^ 2) ^ QLineReduction.violations u v x *
        ((2 : K) ^ l * activity q ^ (∑ j, (x (pins j)).toNat)) := by
    rw [← Finset.mul_sum, leaf_sum]
  simp_rw [inner]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro x
  ring

def normalized (u v : Fin m → V) (pins : Fin l → V) (q : K) : K :=
  Cumulant.D q (QLineNonroot.precedence _) (query K u v pins) /
    (q ^ offset u v pins * (2 : K) ^ l)

theorem normalized_eq (u v : Fin m → V) (pins : Fin l → V) (q : K) (hq : q ≠ 0) :
    normalized u v pins q =
      ∑ x : V → Bool, (q ^ 2) ^ (QLineReduction.violations u v x) *
        activity q ^ (∑ j, (x (pins j)).toNat) := by
  unfold normalized
  rw [query_eq, mul_div_cancel_left₀ _]
  exact mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (by norm_num))

end
end QLineLeaf
