import Core.QLineBoardOrder

namespace QLineBoard
open Equiv Finset
open Classical
noncomputable section

variable {V : Type} [Fintype V] {k : V → ℕ}
variable (D : Orders k)

@[simp] theorem row_left_lt_extra (a : Token k) (b : Bool) (v : V) :
    D.rowKey (.inl (a,b)) < D.rowKey (.inr v) := by
  have h := (D.rowKeys b a).isLt
  cases b <;> simp only [Orders.rowKey,Bool.toNat_false,Bool.toNat_true,
    mul_zero,zero_add,mul_one] <;> omega

@[simp] theorem row_extra_not_lt_left (a : Token k) (b : Bool) (v : V) :
    ¬ D.rowKey (.inr v) < D.rowKey (.inl (a,b)) :=
  not_lt_of_gt (row_left_lt_extra D a b v)

@[simp] theorem row_false_lt_true (a b : Token k) :
    D.rowKey (.inl (a,false)) < D.rowKey (.inl (b,true)) := by
  have h := (D.rowKeys false a).isLt
  simp only [Orders.rowKey,Bool.toNat_false,Bool.toNat_true,mul_zero,zero_add,mul_one]
  omega

@[simp] theorem row_true_not_lt_false (a b : Token k) :
    ¬ D.rowKey (.inl (a,true)) < D.rowKey (.inl (b,false)) :=
  not_lt_of_gt (row_false_lt_true D b a)

theorem row_lane_iff (a b : Token k) (u : Bool) :
    D.rowKey (.inl (a,u)) < D.rowKey (.inl (b,u)) ↔
      D.rowKeys u a < D.rowKeys u b := by
  change (_ + _ < _ + _) ↔ _
  exact Nat.add_lt_add_iff_left

theorem col_iff_of_group_ne {a b : Cell k} (h : group k a ≠ group k b) :
    D.colKey a < D.colKey b ↔ D.baseCol (group k a) < D.baseCol (group k b) := by
  have ha := Orders.lane_small a
  have hb := Orders.lane_small b
  have ne : D.baseCol (group k a) ≠ D.baseCol (group k b) := fun h' => h (D.colInjective h')
  unfold Orders.colKey
  omega

theorem col_iff_of_group_eq {a b : Cell k} (h : group k a = group k b) :
    D.colKey a < D.colKey b ↔ lane k a < lane k b := by
  simp [Orders.colKey,h]

omit [Fintype V] in
@[simp] theorem straight_symm_left (x : V → Bool) (t : Token k) (b : Bool) :
    (straight k x).symm (.inl (t,b)) = .inl ((base k x).symm t,b) := rfl

omit [Fintype V] in
@[simp] theorem straight_symm_right (x : V → Bool) (v : V) :
    (straight k x).symm (.inr v) = .inr v := rfl

omit [Fintype V] in
private theorem token_zero_iff (v : V) (i : Fin (k v+1)) :
    (⟨v,i⟩ : Token k) = ⟨v,0⟩ ↔ i=0 := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

private def gain (x : V → Bool) (a b : Cell k) : ℕ :=
  if lane k a=1 ∧ b=.inl (group k a,true) ∧
      group k a=bridge k (owner k a) ∧ x (owner k a)=true then 1 else 0

private def loss (x : V → Bool) (a b : Cell k) : ℕ :=
  if lane k a=2 ∧ b=.inr (owner k a) ∧
      group k a=bridge k (owner k a) ∧ x (owner k a)=true then 1 else 0

private theorem patch (x : V → Bool) (a b : Cell k) :
    D.inversion (run k x) ((straight k x).symm a) ((straight k x).symm b) + loss x a b =
    D.inversion (straight k x) ((straight k x).symm a) ((straight k x).symm b) + gain x a b := by
  simp only [Orders.inversion,run,trans_apply,apply_symm_apply]
  by_cases eq : group k a=group k b
  · have tw : group k (twist k x b)=group k (twist k x a) := by simp [eq]
    simp only [col_iff_of_group_eq D tw,col_iff_of_group_eq D eq.symm]
    rcases a with ⟨⟨v,i⟩,u⟩|v <;> rcases b with ⟨⟨w,j⟩,t⟩|w
    · change (⟨v,i⟩ : Token k)=⟨w,j⟩ at eq
      cases eq
      by_cases hi : i=0 <;> cases hx : x v <;> cases u <;> cases t <;>
        (simp [gain,loss,group,owner,lane,twist,bridge,hi,hx] <;>
          first | rfl | exact mt (token_zero_iff (k:=k) v i).mp hi)
    · change (⟨v,i⟩ : Token k)=⟨w,0⟩ at eq
      cases eq
      cases hx : x v <;> cases u <;> simp [gain,loss,group,owner,lane,twist,bridge,hx]
      rfl
    · change (⟨v,0⟩ : Token k)=⟨w,j⟩ at eq
      cases eq
      cases hx : x v <;> cases t <;> simp [gain,loss,group,owner,lane,twist,bridge,hx]
    · have vw : v=w := congrArg Sigma.fst eq
      subst w
      cases hx : x v <;> simp [gain,loss,group,owner,lane,twist,bridge,hx]
  · have tw : group k (twist k x b)≠group k (twist k x a) := by
      simpa using Ne.symm eq
    simp only [col_iff_of_group_ne D tw, col_iff_of_group_ne D (Ne.symm eq),group_twist]
    have ng : gain x a b=0 := by
      unfold gain
      rw [if_neg]
      intro h
      exact eq (by rw [h.2.1]; rfl)
    have nl : loss x a b=0 := by
      unfold loss
      rw [if_neg]
      intro h
      exact eq (by rw [h.2.1]; exact h.2.2.1)
    rw [ng,nl]

theorem sum_bool_nat (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  rw [show (univ : Finset Bool) = {false,true} by decide]
  simp

private theorem gain_sum (x : V → Bool) :
    (∑ a : Cell k, ∑ b, gain x a b) = ∑ v : V, if x v then 1 else 0 := by
  have null (v : V) (b : Cell k) : gain x (.inr v) b=0 := by simp [gain,lane]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [sum_bool_nat, null,sum_const_zero,add_zero]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  have eq (i : Fin (k v+1)) :
      (∑ b : Cell k, gain x (.inl (⟨v,i⟩,false)) b) +
      (∑ b : Cell k, gain x (.inl (⟨v,i⟩,true)) b) = if i=0 ∧ x v=true then 1 else 0 := by
    by_cases hi : i=0 <;> cases hx : x v <;> simp [gain,group,lane,owner,hi,hx,bridge]
    · let c : Cell k := .inl (⟨v,0⟩,true)
      have setEq : (univ.filter (fun b : Cell k => b=c ∧ (⟨v,0⟩ : Token k)=⟨v,0⟩)) = {c} := by
        ext b
        simp only [mem_filter,mem_univ,true_and,mem_singleton,and_true]
      change (univ.filter (fun b : Cell k => b=c ∧ (⟨v,0⟩ : Token k)=⟨v,0⟩)).card = 1
      rw [setEq,card_singleton]
    · exact mt (token_zero_iff (k:=k) v i).mp hi
  simp_rw [eq]
  cases x v <;> simp [Finset.sum_ite_eq']

private theorem loss_sum (x : V → Bool) :
    (∑ a : Cell k, ∑ b, loss x a b) = ∑ v : V, if x v then 1 else 0 := by
  have null (v : V) (b : Cell k) : loss x (.inr v) b=0 := by simp [loss,lane]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [sum_bool_nat, null, sum_const_zero, add_zero]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  have eq (i : Fin (k v+1)) :
      (∑ b : Cell k, loss x (.inl (⟨v,i⟩,false)) b) +
      (∑ b : Cell k, loss x (.inl (⟨v,i⟩,true)) b) = if i=0 ∧ x v=true then 1 else 0 := by
    by_cases hi : i=0 <;> cases hx : x v <;> simp [loss,group,lane,owner,hi,hx,bridge]
    · let c : Cell k := .inr v
      have setEq : (univ.filter (fun b : Cell k => b=c ∧ (⟨v,0⟩ : Token k)=⟨v,0⟩)) = {c} := by
        ext b
        simp only [mem_filter,mem_univ,true_and,mem_singleton,and_true]
      change (univ.filter (fun b : Cell k => b=c ∧ (⟨v,0⟩ : Token k)=⟨v,0⟩)).card = 1
      rw [setEq,card_singleton]
    · exact mt (token_zero_iff (k:=k) v i).mp hi
  simp_rw [eq]
  cases x v <;> simp [Finset.sum_ite_eq']

/-- The extra row and its two bridge twins see two inversions before and after the twist. -/
theorem count_run_eq_straight (x : V → Bool) : D.count (run k x) = D.count (straight k x) := by
  have eq := Finset.sum_congr rfl fun (a : Cell k) (_ : a∈univ) =>
    Finset.sum_congr rfl fun (b : Cell k) (_ : b∈univ) => patch D x a b
  simp only [Finset.sum_add_distrib, gain_sum, loss_sum] at eq
  apply Nat.add_right_cancel at eq
  unfold Orders.count
  have reindex (p : Perm (Cell k)) :
      (∑ a, ∑ b, D.inversion p ((straight k x).symm a) ((straight k x).symm b)) =
        ∑ a, ∑ b, D.inversion p a b := by
    calc
      _ = ∑ a, ∑ b, D.inversion p ((straight k x).symm a) b := by
        apply sum_congr rfl
        intro a _
        exact (straight k x).symm.sum_comp _
      _ = _ := (straight k x).symm.sum_comp (fun a => ∑ b, D.inversion p a b)
  rw [reindex, reindex] at eq
  exact eq

end
end QLineBoard
