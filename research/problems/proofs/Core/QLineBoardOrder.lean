import Core.QLineBoard

namespace QLineBoard
open Equiv Finset
open Classical

noncomputable section

variable {V : Type} [Fintype V] {k : V → ℕ}

structure Orders (k : V → ℕ) where
  rowKeys : Bool → Token k ≃ Fin (Fintype.card (Token k))
  baseCol : Token k → ℕ
  colInjective : Function.Injective baseCol

namespace Orders

variable (D : Orders k)

abbrev side := Fintype.card (Cell k)
abbrev tokens := Fintype.card (Token k)

theorem side_formula :
    side (k:=k) = 2*(∑ v : V, (k v+1)) + Fintype.card V := by
  simp [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,mul_comm]

def rowKey : Cell k → ℕ
  | .inl (t,b) => (Fintype.card (Token k))*b.toNat + (D.rowKeys b t).val
  | .inr v => 2*(Fintype.card (Token k)) + (Fintype.equivFin V v).val

def colKey : Cell k → ℕ := fun c => 3*D.baseCol (group k c)+lane k c

theorem rowKey_inj : Function.Injective D.rowKey := by
  rintro (⟨a,b⟩|v) (⟨a',b'⟩|v') h
  · have la := (D.rowKeys b a).isLt
    have lb := (D.rowKeys b' a').isLt
    change (Fintype.card (Token k))*b.toNat + (D.rowKeys b a).val =
      (Fintype.card (Token k))*b'.toNat + (D.rowKeys b' a').val at h
    cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, zero_add, mul_one] at h <;> try omega
    · exact congrArg Sum.inl (Prod.ext ((D.rowKeys false).injective (Fin.ext h)) rfl)
    · exact congrArg Sum.inl (Prod.ext ((D.rowKeys true).injective (Fin.ext (Nat.add_left_cancel h))) rfl)
  · have la := (D.rowKeys b a).isLt
    change (Fintype.card (Token k))*b.toNat + (D.rowKeys b a).val =
      2*(Fintype.card (Token k))+(Fintype.equivFin V v').val at h
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, zero_add, mul_one] at h <;> omega
  · have lb := (D.rowKeys b' a').isLt
    change 2*(Fintype.card (Token k))+(Fintype.equivFin V v).val =
      (Fintype.card (Token k))*b'.toNat + (D.rowKeys b' a').val at h
    cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, zero_add, mul_one] at h <;> omega
  · exact congrArg Sum.inr ((Fintype.equivFin V).injective (Fin.ext (by simpa [rowKey] using h)))

omit [Fintype V] in
theorem lane_small (c : Cell k) : lane k c < 3 := by
  rcases c with ⟨a,_|_⟩|v <;> simp [lane]

omit [Fintype V] in
theorem group_lane_inj {a b : Cell k} (g : group k a=group k b) (l : lane k a=lane k b) :
    a=b := by
  rcases a with ⟨a,_|_⟩|v <;> rcases b with ⟨b,_|_⟩|w <;> simp [group,lane] at g l ⊢
  all_goals first | exact g | exact congrArg Sigma.fst g

theorem colKey_inj : Function.Injective (colKey D) := by
  intro a b h
  have ha := lane_small a
  have hb := lane_small b
  unfold colKey at h
  exact group_lane_inj (D.colInjective (by omega)) (by omega)

theorem ranks_lt_iff {T : Type} [Fintype T] (f : T → ℕ) (inj : Function.Injective f) (x y : T) :
    Schedule321.ranks f x < Schedule321.ranks f y ↔ f x < f y := by
  refine ⟨fun h => ?_, Schedule321.ranks_lt f⟩
  rcases lt_trichotomy (f x) (f y) with a|a|a
  · exact a
  · exact False.elim ((ne_of_lt h) (congrArg _ (inj a)))
  · exact False.elim ((not_lt_of_gt (Schedule321.ranks_lt f a)) h)

def row := Schedule321.ranks D.rowKey
def col := Schedule321.ranks (colKey D)

def physical : Perm (Cell k) ≃ Perm (Fin (side (k:=k))) where
  toFun p := (D.row.symm.trans p).trans D.col
  invFun p := (D.row.trans p).trans D.col.symm
  left_inv p := by ext; simp
  right_inv p := by ext; simp

def board (R : Type*) [Zero R] [One R] : Matrix (Fin (side (k:=k))) (Fin (side (k:=k))) R :=
  fun i j => if j=D.col (D.row.symm i) ∨ j=D.col (step k (D.row.symm i)) then 1 else 0

theorem board_values (R : Type*) [Zero R] [One R] (i j : Fin (side (k:=k))) :
    D.board R i j=0 ∨ D.board R i j=1 := by
  unfold board
  split <;> simp

theorem board_row_sparse (R : Type*) [Zero R] [One R] (i : Fin (side (k:=k))) :
    (univ.filter fun j => D.board R i j≠0).card ≤ 2 := by
  calc
    _ ≤ ({D.col (D.row.symm i),D.col (step k (D.row.symm i))} : Finset _).card := by
      apply card_le_card
      intro j hj
      have h := (mem_filter.mp hj).2
      by_contra no
      simp only [mem_insert,mem_singleton] at no
      exact h (by simp [board,no])
    _ ≤ 2 := by
      simpa using card_insert_le (s:={D.col (step k (D.row.symm i))}) (D.col (D.row.symm i))

theorem board_col_sparse (R : Type*) [Zero R] [One R] (j : Fin (side (k:=k))) :
    (univ.filter fun i => D.board R i j≠0).card ≤ 2 := by
  calc
    _ ≤ ({D.row (D.col.symm j),D.row ((step k).symm (D.col.symm j))} : Finset _).card := by
      apply card_le_card
      intro i hi
      have h := (mem_filter.mp hi).2
      suffices j=D.col (D.row.symm i) ∨ j=D.col (step k (D.row.symm i)) by
        simp only [mem_insert,mem_singleton]
        rcases this with this|this
        · exact Or.inl (by rw [this,Equiv.symm_apply_apply,Equiv.apply_symm_apply])
        · exact Or.inr (by rw [this,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply])
      by_contra no
      exact h (by simp [board,no])
    _ ≤ 2 := by
      simpa using card_insert_le (s:={D.row ((step k).symm (D.col.symm j))}) (D.row (D.col.symm j))

def inversion (p : Perm (Cell k)) (a b : Cell k) : ℕ :=
  if D.rowKey a < D.rowKey b ∧ colKey D (p b) < colKey D (p a) then 1 else 0

def count (p : Perm (Cell k)) : ℕ := ∑ a, ∑ b, D.inversion p a b

theorem count_physical (p : Perm (Cell k)) : (MarkedSign.invs (physical D p)).card = D.count p := by
  classical
  simp only [MarkedSign.invs,card_eq_sum_ones,sum_filter, Fintype.sum_prod_type,count]
  refine Fintype.sum_equiv D.row.symm _ _ fun a => ?_
  refine Fintype.sum_equiv D.row.symm _ _ fun b => ?_
  unfold inversion
  congr 1
  apply propext
  have hr := ranks_lt_iff D.rowKey D.rowKey_inj (D.row.symm a) (D.row.symm b)
  have hc := ranks_lt_iff (colKey D) D.colKey_inj (p (D.row.symm b)) (p (D.row.symm a))
  change _ ↔ D.rowKey (D.row.symm a) < D.rowKey (D.row.symm b) ∧ _
  change D.row _ < D.row _ ↔ _ at hr
  change D.col _ < D.col _ ↔ _ at hc
  simpa [physical] using and_congr hr hc

def qPermanent {R : Type*} [CommSemiring R] (q : R) : R :=
  ∑ p : Perm (Fin (side (k:=k))), q^(MarkedSign.invs p).card * ∏ i, D.board R i (p i)

theorem qPermanent_matches {R : Type*} [CommSemiring R] (q : R) :
    D.qPermanent q = ∑ x : V → Bool, q^(D.count (run k x)) := by
  classical
  have term (p : Perm (Cell k)) :
      (∏ i, D.board R i (D.physical p i)) =
        if ∀ c, p c=c ∨ p c=step k c then 1 else 0 := by
    rw [←D.row.prod_comp]
    have eq (c : Cell k) : D.board R (D.row c) (D.physical p (D.row c)) =
        if p c=c ∨ p c=step k c then 1 else 0 := by
      simp [board,physical]
    simp_rw [eq]
    by_cases good : ∀ c,p c=c ∨ p c=step k c
    · simp [good]
    · obtain ⟨c,hc⟩ := not_forall.mp good
      rw [if_neg good]
      exact Finset.prod_eq_zero (mem_univ c) (if_neg hc)
  unfold qPermanent
  rw [←D.physical.sum_comp]
  simp_rw [D.count_physical,term,mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter]
  let : Fintype (Supported k) := Fintype.ofEquiv (V → Bool) (matching k)
  calc
    _ = ∑ p : Supported k, q^(D.count p.val) := by
      apply Finset.sum_subtype
      intro p
      exact Finset.mem_filter_univ p
    _ = _ := ((matching k).sum_comp (fun p => q^(D.count p.val))).symm

end Orders
end
end QLineBoard
