import Core.QLineBoardGraph
import Core.QLineBoardCount
import Core.QLineInterpolation

namespace QLineNonroot
open Equiv Finset
open Classical
open QLineBoard QLineGraph QLineReduction
noncomputable section

variable {V : Type} [Fintype V] {m : ℕ}

def edges (u v : Fin m → V) : Edges (orders u v) m where
  site := QLineGraph.site u v
  forward := row_forward u v
  second := by
    intro a b
    refine (row_second u v a b).trans (Iff.of_eq ?_)
    exact if_congr Iff.rfl rfl rfl
  interaction := QLineGraph.interaction u v

@[simp] theorem count_violations (u v : Fin m → V) (x : V → Bool) :
    (edges u v).violations x = QLineReduction.violations u v x := by
  unfold Edges.violations QLineReduction.violations
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine sum_congr rfl fun e _ => ?_
  change (if x (u e)=true ∧ x (v e)=true then 1 else 0) =
    if x (u e) && x (v e) then 1 else 0
  cases x (u e) <;> cases x (v e) <;> rfl

abbrev precedence (n : ℕ) : Fin n → Fin n → Bool :=
  fun a b => decide (a < b)

def baseline (u v : Fin m → V) : ℕ :=
  (orders u v).count (run (QLineGraph.k m) (fun _ => false))

theorem D_eq {R : Type*} [CommRing R] (u v : Fin m → V) (q : R) :
    Cumulant.D q (precedence _) ((orders u v).board R) =
      q^(baseline u v) * ∑ x : V → Bool, (q^2)^(QLineReduction.violations u v x) := by
  simpa only [Cumulant.D, Cumulant.invs_fin, baseline, Orders.qPermanent, count_violations] using
    (edges u v).qPermanent_graph q

theorem D_weighted_eq {R : Type*} [CommRing R] (u v : Fin m → V) (q : R) (w : V → R) :
    Cumulant.D q (precedence _) ((orders u v).weightedBoard w) =
      q^(baseline u v) * ∑ x : V → Bool,
        (q^2)^(QLineReduction.violations u v x) * ∏ z : V, if x z then w z else 1 := by
  simpa only [Cumulant.D, Cumulant.invs_fin, baseline, Orders.weightedPermanent, count_violations] using
    (edges u v).weightedPermanent_graph q w

theorem board_sparse (R : Type*) [Zero R] [One R] (u v : Fin m → V) :
    (∀ i j, (orders u v).board R i j = 0 ∨ (orders u v).board R i j = 1) ∧
    (∀ i, (univ.filter fun j => (orders u v).board R i j ≠ 0).card ≤ 2) ∧
    (∀ j, (univ.filter fun i => (orders u v).board R i j ≠ 0).card ≤ 2) := by
  classical
  exact ⟨(orders u v).board_values R,(orders u v).board_row_sparse R,(orders u v).board_col_sparse R⟩

/-- Each original edge occurs once for each value of the copy coordinate. -/
def repeatEdges (j : ℕ) (u : Fin m → V) : Fin (m*j) → V :=
  fun e => u (finProdFinEquiv.symm e).1

omit [Fintype V] in
theorem repeated_violations (u v : Fin m → V) (j : ℕ) (x : V → Bool) :
    QLineReduction.violations (repeatEdges j u) (repeatEdges j v) x =
      j*QLineReduction.violations u v x := by
  simp only [QLineReduction.violations, card_eq_sum_ones, sum_filter]
  rw [←(finProdFinEquiv : Fin m × Fin j ≃ Fin (m*j)).sum_comp]
  simp only [repeatEdges,Equiv.symm_apply_apply,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : (x (u e) && x (v e)) = true <;> simp [h]

abbrev queryOrder (V : Type) [Fintype V] (m j : ℕ) :=
  Orders.side (k:=QLineGraph.k (V:=V) (m*j))

def queryBoard (R : Type*) [Zero R] [One R] (u v : Fin m → V) (j : ℕ) :
    Matrix (Fin (queryOrder V m j)) (Fin (queryOrder V m j)) R :=
  (orders (repeatEdges j u) (repeatEdges j v)).board R

def queryOffset (u v : Fin m → V) (j : ℕ) : ℕ :=
  baseline (repeatEdges j u) (repeatEdges j v)

theorem query_order (u v : Fin m → V) (j : ℕ) :
    queryOrder V m j = (8*(m*j)+3)*Fintype.card V :=
  QLineGraph.size (repeatEdges j u) (repeatEdges j v)

theorem query_order_bound (u v : Fin m → V) (j : Fin (m+1)) :
    queryOrder V m j.val ≤ (8*m*m+3)*Fintype.card V := by
  rw [query_order u v]
  have h : m*j.val ≤ m*m := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ j.isLt)
  refine Nat.mul_le_mul_right _ ?_
  rw [Nat.mul_assoc]
  omega

theorem query_sparse (R : Type*) [Zero R] [One R] (u v : Fin m → V) (j : ℕ) :
    (∀ i d, queryBoard R u v j i d = 0 ∨ queryBoard R u v j i d = 1) ∧
    (∀ i, (univ.filter fun d => queryBoard R u v j i d ≠ 0).card ≤ 2) ∧
    (∀ d, (univ.filter fun i => queryBoard R u v j i d ≠ 0).card ≤ 2) :=
  board_sparse R (repeatEdges j u) (repeatEdges j v)

theorem query_eval {K : Type*} [Field K] (u v : Fin m → V) (q : K) (hq : q ≠ 0) (j : ℕ) :
    Cumulant.D q (precedence _) (queryBoard K u v j) / q^(queryOffset u v j) =
      ∑ x : V → Bool, q^(2*j*QLineReduction.violations u v x) := by
  unfold queryBoard queryOffset
  rw [D_eq, mul_div_cancel_left₀ _ (pow_ne_zero _ hq)]
  apply sum_congr rfl
  intro x _
  rw [repeated_violations,←pow_mul,Nat.mul_assoc]

theorem powers_injective {K : Type*} [Field K] (q : K) (hq : q ≠ 0)
    (nonroot : ∀ j : ℕ, 0 < j → q^j ≠ 1) :
    Function.Injective (fun j : ℕ => q^j) := by
  have unequal (a b : ℕ) (lt : a < b) : q^a ≠ q^b := by
    intro e
    have eq : q^a * q^(b-a) = q^a * 1 := by
      rw [←pow_add, Nat.add_sub_of_le lt.le, mul_one, e]
    exact nonroot (b-a) (by omega) (mul_left_cancel₀ (pow_ne_zero a hq) eq)
  intro a b eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact unequal a b lt eq
  · exact unequal b a lt eq.symm

/-- The oracle is used on the displayed binary boards only, with one query for each
index in Fin (m+1). The ordering is the natural strict order on physical rows and columns. -/
theorem oracle_recovery {K : Type*} [Field K] (u v : Fin m → V) (q : K)
    (powers : Function.Injective (fun t : ℕ => q^t))
    (oracle : ∀ n : ℕ, Matrix (Fin n) (Fin n) K → K)
    (correct : ∀ j : Fin (m+1), oracle _ (queryBoard K u v j.val) =
      Cumulant.D q (precedence _) (queryBoard K u v j.val)) :
    (Lagrange.interpolate univ (fun j : Fin (m+1) => q^(2*j.val))
      (fun j : Fin (m+1) => oracle _ (queryBoard K u v j.val) /
        q^(queryOffset u v j.val))).eval 0 = (QLineFourier.independentCount u v : K) := by
  have hq : q ≠ 0 := by
    intro h
    have eq : q^1 = q^2 := by simp [h]
    have : (1:ℕ)=2 := powers eq
    omega
  let samples := fun j : Fin (m+1) =>
    oracle _ (queryBoard K u v j.val) / q^(queryOffset u v j.val)
  have values (j : Fin (m+1)) :
      samples j = ∑ x : V → Bool, q^(2*j.val*QLineReduction.violations u v x) :=
    (congrArg (fun t => t / q^(queryOffset u v j.val)) (correct j)).trans
      (query_eval u v q hq j.val)
  have cap : (QLineReduction.badPoly K u v).natDegree ≤ m := by
    simpa only [Fintype.card_fin] using (QLineReduction.badPoly_degree (R:=K) u v)
  rw [QLineReduction.recover (QLineReduction.badPoly K u v) cap _ samples
    (fun a b h => Fin.ext (by have := powers h; omega))
    (fun j => (QLineReduction.badPoly_eval u v q j).trans (values j).symm),
    QLineReduction.badPoly_zero]

end
end QLineNonroot
