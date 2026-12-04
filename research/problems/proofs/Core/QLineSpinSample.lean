import Core.QLineNonroot
import Core.QLinePhaseGraph
import Core.QLineSwapIterate

namespace QLineSpinSample
open Equiv Finset QLineBoard QLineNonroot QLinePhaseGraph QLineSwap
open Classical
noncomputable section

variable {V : Type} [Fintype V] {m : ℕ}

def edgeLeft (u v : Fin m → V) (e : Fin (links u v).length) := ((links u v).get e).1
def edgeRight (u v : Fin m → V) (e : Fin (links u v).length) := ((links u v).get e).2
def geom (u v : Fin m → V) := QLineGraph.orders (edgeLeft u v) (edgeRight u v)

def offset (u v : Fin m → V) := baseline (edgeLeft u v) (edgeRight u v)

private theorem active_eq {W : Type} (f : W → Bool) (l : List (W × W)) :
    QLineReduction.violations (fun i => (l.get i).1) (fun i => (l.get i).2) f =
      active f l := by
  rw [QLineReduction.violations,card_eq_sum_ones,sum_filter]
  have h (p : W × W) : (if f p.1 && f p.2 then (1:ℕ) else 0) = (f p.1 && f p.2).toNat := by
    cases (f p.1 && f p.2) <;> rfl
  simp_rw [h]
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l (fun p => (f p.1 && f p.2).toNat))

private theorem chosen_countP {W : Type} (f : W → Bool) (l : List W) :
    chosen f l=l.countP f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons]
    simp only [chosen,List.map_cons,List.sum_cons] at ih ⊢
    cases f a <;> simp [ih,Nat.add_comm]

private theorem summed_counts {W : Type} [Fintype W] [DecidableEq W] (f : W → Bool) (l : List W) :
    (∑ v : W, if f v then l.count v else 0) = chosen f l := by
  rw [chosen_countP,←sum_filter]
  calc
    _ = ∑ v ∈ l.toFinset with f v, l.count v := by
      symm
      apply sum_subset
      · intro v hv
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      · intro v hv hn
        apply List.count_eq_zero.mpr
        intro hm
        exact hn (mem_filter.mpr ⟨List.mem_toFinset.mpr hm,(mem_filter.mp hv).2⟩)
    _ = _ := by
      rw [sum_filter_count_eq_countP (fun v => f v=true) l]
      apply List.countP_congr
      intro v _
      exact Bool.decide_iff (f v=true)

private theorem product_weights {W : Type} [Fintype W]
    (t : ℂ) (l : List W) (j : ℕ) (f : W → Bool) :
    (∏ z : W, if f z then t^(j*l.count z) else 1) = t^(j*chosen f l) := by
  have h (z : W) : (if f z then t^(j*l.count z) else 1) = t^(j*(if f z then l.count z else 0)) := by
    cases f z <;> simp
  simp_rw [h,Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,summed_counts]

private def replicateEach {W : Type} (j : ℕ) (l : List W) : List W := l.flatMap (List.replicate j)

private theorem replicateEach_length {W : Type} (j : ℕ) (l : List W) :
    (replicateEach j l).length = j*l.length := by
  induction l with
  | nil => simp [replicateEach]
  | cons a l ih =>
    rw [show replicateEach j (a::l)=List.replicate j a ++ replicateEach j l from rfl]
    rw [List.length_append,List.length_replicate,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem replicateEach_count {W : Type} (j : ℕ) (l : List W) (f : W → Bool) :
    (replicateEach j l).countP f = j*l.countP f := by
  induction l with
  | nil => simp [replicateEach]
  | cons a l ih =>
    rw [show replicateEach j (a::l)=List.replicate j a ++ replicateEach j l from rfl]
    rw [List.countP_append,List.countP_replicate,ih,List.countP_cons]
    cases f a <;> simp [Nat.mul_succ,Nat.add_comm]

private theorem replicateEach_mem {W : Type} {j : ℕ} {l : List W} {a : W}
    (h : a ∈ replicateEach j l) : a ∈ l := by
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
  exact (List.eq_of_mem_replicate hm) ▸ hb

variable {W : Type} [Fintype W] {k : W → ℕ}

private def hit (D : Orders k) (p : Perm (Fin (Orders.side (k:=k)))) (z : W) : Bool :=
  decide (p (D.markedRow z)=D.markedCol z)

private def marks (D : Orders k) (j : ℕ) (l : List W) :=
  (replicateEach j l).map fun z => (D.markedRow z,D.markedCol z)

private abbrev support (D : Orders k) (i j : Fin (Orders.side (k:=k))) := D.board ℂ i j ≠ 0

private theorem supported_marks (D : Orders k) (j : ℕ) (l : List W) :
    ∀ e ∈ marks D j l, support D e.1 e.2 := by
  intro e he
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  simp [support]

private theorem marked_count (D : Orders k) (j : ℕ) (l : List W)
    (p : Perm (Fin (Orders.side (k:=k)))) :
    (marks D j l).countP (uses p) = j*chosen (hit D p) l := by
  rw [marks,List.countP_map]
  exact (replicateEach_count j l (hit D p)).trans (congrArg (j*·) (chosen_countP _ _).symm)

private theorem ordered_inversions {n : ℕ} (p : Perm (Fin n)) :
    IntercyclicPin.countInv p = Cumulant.invs (precedence n) p := by
  rw [←invSum_old_eq_countInv]
  unfold invSum Cumulant.invs
  simp [oldPoint, inv, Bool.and_eq_true]

private theorem weighted_bridge (D : Orders k) (j : ℕ) (l : List W) :
    weightedValue (support D) (fun p => (1+Complex.I)^((marks D j l).countP (uses p.val))) =
      Cumulant.D Complex.I (precedence _)
        (D.weightedBoard (fun z => (1+Complex.I)^(j*l.count z))) := by
  let w := fun z : W => (1+Complex.I)^(j*l.count z)
  have factors (p : Perm (Fin (Orders.side (k:=k)))) :
      (∏ r, D.edgeWeight w r (p r)) = (1+Complex.I)^((marks D j l).countP (uses p)) := by
    rw [marked_count,←product_weights]
    rw [←D.row.prod_comp,Fintype.prod_sum_type]
    simp only [Orders.edgeWeight,Equiv.symm_apply_apply,prod_const_one,one_mul]
    apply prod_congr rfl
    intro z _
    unfold hit
    simp only [Bool.decide_iff]
    exact if_congr Iff.rfl rfl rfl
  have binary (i d : Fin (Orders.side (k:=k))) :
      (if support D i d then (1:ℂ) else 0) = D.board ℂ i d := by
    obtain h|h := D.board_values ℂ i d <;> simp [support,h]
  rw [weightedValue_eq_qperm (support D)
    (fun p => (1+Complex.I)^((marks D j l).countP (uses p)))]
  unfold Cumulant.D
  apply sum_congr rfl
  intro p _
  rw [ordered_inversions,←factors]
  simp only [Orders.weightedBoard,Finset.prod_mul_distrib,binary]
  dsimp [w]
  ac_rfl

private theorem sampled_value (u v : Fin m → V) (j : ℕ) :
    weightedValue (support (geom u v))
      (fun p => (1+Complex.I)^((marks (geom u v) j (pins u v)).countP (uses p.val))) =
    Complex.I ^ offset u v * (QLineFourier.spinPoly u v).eval ((1+Complex.I)^j) := by
  rw [weighted_bridge]
  unfold geom offset
  rw [D_weighted_eq, QLinePhaseGraph.spin_eq]
  congr 1
  apply sum_congr (Finset.ext (fun _ => by simp))
  intro f _
  have h : QLineReduction.violations (edgeLeft u v) (edgeRight u v) f = active f (links u v) :=
    active_eq f (links u v)
  rw [h,Complex.I_sq,product_weights,pow_mul]

private theorem support_degree (D : Orders k) : Degree (support D) 3 :=
  ⟨fun r => (D.board_row_sparse ℂ r).trans (Nat.le_succ 2),
    fun c => (D.board_col_sparse ℂ c).trans (Nat.le_succ 2)⟩

abbrev SparseBinary (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ r c, B r c = 0 ∨ B r c = 1) ∧
  (∀ r, (univ.filter fun c => B r c ≠ 0).card ≤ 3) ∧
  (∀ c, (univ.filter fun r => B r c ≠ 0).card ≤ 3)

/-- One physical binary board realizes one of the spin-polynomial evaluations. -/
theorem sample (u v : Fin m → V) (j : ℕ) :
    ∃ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ),
      N = (104*m+3)*(Fintype.card V+9*m)+100*m*j ∧ SparseBinary N B ∧
      Cumulant.D Complex.I (precedence N) B =
        Complex.I ^ offset u v * (QLineFourier.spinPoly u v).eval ((1+Complex.I)^j) := by
  let D := geom u v
  obtain ⟨N,B,decB,sz,degree,val⟩ := iterate_positive (support D) (support_degree D)
    (marks D j (pins u v)) (supported_marks D j (pins u v))
  let := decB
  refine ⟨N,Matrix.of fun r c => if B r c then 1 else 0,?_,?_,?_⟩
  · rw [sz,marks,List.length_map,replicateEach_length,length_pins]
    change Fintype.card (Cell (QLineGraph.k (V:=Vertex V (Fin m)) (links u v).length)) +
      4*(j*(25*m)) = _
    rw [QLineGraph.size (edgeLeft u v) (edgeRight u v),length_links]
    simp [Vertex,Slot,Fintype.card_sum,Fintype.card_prod]
    ring
  · refine ⟨fun r c => ?_,?_,?_⟩
    · change (if B r c then (1:ℂ) else 0) = 0 ∨ (if B r c then 1 else 0) = 1
      split <;> simp
    · intro r
      calc
        _ = (univ.filter (B r)).card := by
          congr 1
          ext c
          by_cases h : B r c <;> simp [h]
        _ ≤ 3 := degree.1 r
    · intro c
      calc
        _ = (univ.filter fun r => B r c).card := by
          congr 1
          ext r
          by_cases h : B r c <;> simp [h]
        _ ≤ 3 := degree.2 c
  · rw [←weightedValue_eq_D,val]
    exact sampled_value u v j

end
end QLineSpinSample
