import Core.QLineBoardOrder

namespace QLineBoard
open Equiv Finset
open Classical

noncomputable section
variable {V : Type} [Fintype V] {k : V → ℕ}

namespace Orders

variable (D : Orders k)

def markedRow (v : V) : Fin (side (k:=k)) := D.row (.inr v)
def markedCol (v : V) : Fin (side (k:=k)) := D.col (.inl (bridge k v,false))

theorem markedRow_injective : Function.Injective D.markedRow :=
  fun _ _ h => Sum.inr.inj (D.row.injective h)

theorem markedCol_injective : Function.Injective D.markedCol :=
  fun _ _ h => congrArg Sigma.fst (congrArg Prod.fst (Sum.inl.inj (D.col.injective h)))

@[simp] theorem marked_supported (R : Type*) [Zero R] [One R] (v : V) :
    D.board R (D.markedRow v) (D.markedCol v) = 1 := by
  simp [board,markedRow,markedCol]

theorem marked_hit (x : V → Bool) (v : V) :
    D.physical (run k x) (D.markedRow v) = D.markedCol v ↔ x v = true := by
  change D.col (run k x (D.row.symm (D.row (.inr v)))) = D.col (.inl (bridge k v,false)) ↔ _
  simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  rw [run_choice]
  cases h : x v <;> simp [owner,h]

def edgeWeight {R : Type*} [One R] (w : V → R)
    (i j : Fin (side (k:=k))) : R :=
  match D.row.symm i with
  | .inl _ => 1
  | .inr v => if j=D.markedCol v then w v else 1

def weightedBoard {R : Type*} [CommSemiring R] (w : V → R) :
    Matrix (Fin (side (k:=k))) (Fin (side (k:=k))) R :=
  fun i j => D.board R i j * D.edgeWeight w i j

@[simp] theorem weightedBoard_marked {R : Type*} [CommSemiring R] (w : V → R) (v : V) :
    D.weightedBoard w (D.markedRow v) (D.markedCol v) = w v := by
  rw [weightedBoard,D.marked_supported,one_mul]
  simp [edgeWeight,markedRow]

theorem weightedBoard_off {R : Type*} [CommSemiring R] (w : V → R)
    (i j : Fin (side (k:=k)))
    (h : ∀ v, i ≠ D.markedRow v ∨ j ≠ D.markedCol v) :
    D.weightedBoard w i j = D.board R i j := by
  have eq : D.edgeWeight w i j=1 := by
    unfold edgeWeight
    cases eq : D.row.symm i with
    | inl a => rfl
    | inr v =>
      have r : i = D.markedRow v :=
        ((D.row.apply_symm_apply i).symm.trans (congrArg D.row eq))
      exact if_neg ((h v).resolve_left (fun no => no r))
  simp [weightedBoard,eq]

def weightedPermanent {R : Type*} [CommSemiring R] (q : R) (w : V → R) : R :=
  ∑ p : Perm (Fin (side (k:=k))), q^(MarkedSign.invs p).card *
    ∏ i, D.weightedBoard w i (p i)

theorem weighted_matches {R : Type*} [CommSemiring R] (q : R) (w : V → R) :
    D.weightedPermanent q w =
      ∑ x : V → Bool, q^(D.count (run k x)) * ∏ v : V, if x v then w v else 1 := by
  classical
  let weight (p : Perm (Cell k)) :=
    ∏ v : V, if D.physical p (D.markedRow v)=D.markedCol v then w v else 1
  have term (p : Perm (Cell k)) :
      (∏ i, D.weightedBoard w i (D.physical p i)) =
        if ∀ c, p c=c ∨ p c=step k c then weight p else 0 := by
    rw [←D.row.prod_comp]
    have eq (c : Cell k) : D.board R (D.row c) (D.physical p (D.row c)) =
        if p c=c ∨ p c=step k c then 1 else 0 := by
      simp [board,physical]
    unfold weightedBoard
    simp_rw [eq]
    by_cases good : ∀ c,p c=c ∨ p c=step k c
    · rw [if_pos good]
      have factors (c : Cell k) : D.edgeWeight w (D.row c) (D.physical p (D.row c)) =
          match c with
          | .inl _ => 1
          | .inr v => if D.physical p (D.markedRow v)=D.markedCol v then w v else 1 := by
        cases c <;> simp [edgeWeight,markedRow]
        exact if_congr Iff.rfl rfl rfl
      calc
        _ = ∏ c : Cell k, D.edgeWeight w (D.row c) (D.physical p (D.row c)) := by
          apply prod_congr rfl
          intro c _
          rw [if_pos (good c),one_mul]
        _ = _ := by
          simp_rw [factors]
          rw [Fintype.prod_sum_type]
          simp only [prod_const_one,one_mul,weight]
    · obtain ⟨c,hc⟩ := not_forall.mp good
      rw [if_neg good]
      exact Finset.prod_eq_zero (mem_univ c) (by simp only [if_neg hc,zero_mul])
  unfold weightedPermanent
  rw [←D.physical.sum_comp]
  simp_rw [D.count_physical,term,mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  let : Fintype (Supported k) := Fintype.ofEquiv (V → Bool) (matching k)
  calc
    _ = ∑ p : Supported k, q^(D.count p.val) * weight p.val := by
      apply Finset.sum_subtype
      intro p
      exact Finset.mem_filter_univ p
    _ = ∑ x : V → Bool, q^(D.count (run k x)) * weight (run k x) :=
      ((matching k).sum_comp (fun p => q^(D.count p.val)*weight p.val)).symm
    _ = _ := by simp only [weight,marked_hit]

end Orders
end
end QLineBoard
