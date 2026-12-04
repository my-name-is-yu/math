import Core.QLineBoardTwist
import Core.QLineBoardWeights

namespace QLineBoard
open Equiv Finset
open Classical

noncomputable section
variable {V : Type} [Fintype V] {k : V → ℕ} {m : ℕ}

structure Edges (D : Orders k) (m : ℕ) where
  site : Fin m × Bool ↪ Token k
  forward : ∀ e, D.rowKeys false (site (e,false)) < D.rowKeys false (site (e,true))
  second : ∀ a b, D.rowKeys true a < D.rowKeys true b ↔
    if (∃ e, a=site (e,false) ∧ b=site (e,true)) ∨ (∃ e, b=site (e,false) ∧ a=site (e,true))
      then D.rowKeys false a < D.rowKeys false b else D.rowKeys false b < D.rowKeys false a
  interaction : ∀ (x : V → Bool) e,
    D.baseCol (base k x (site (e,true))) < D.baseCol (base k x (site (e,false))) ↔
      x (site (e,false)).1 = true ∧ x (site (e,true)).1 = true

namespace Edges

variable {D : Orders k} (E : Edges D m)

def violations (x : V → Bool) : ℕ :=
  ∑ e : Fin m, if x (E.site (e,false)).1 = true ∧ x (E.site (e,true)).1 = true then 1 else 0

private abbrev marked (a b : Token k) : Prop := ∃ e, a=E.site (e,false) ∧ b=E.site (e,true)

private abbrev colInv (x : V → Bool) (a b : Token k) : Prop :=
  D.baseCol (base k x b) < D.baseCol (base k x a)

private def sameLane (x : V → Bool) (a b : Token k) (u : Bool) : ℕ :=
  if D.rowKeys u a < D.rowKeys u b ∧ colInv (D:=D) x a b then 1 else 0

private def colCount (x : V → Bool) : ℕ :=
  ∑ a : Token k, ∑ b : Token k, if colInv (D:=D) x a b then 1 else 0

private theorem colCount_constant (x : V → Bool) :
    colCount (D:=D) x = colCount (D:=D) (fun _ => false) := by
  unfold colCount colInv
  trans ∑ a : Token k, ∑ b : Token k, if D.baseCol b < D.baseCol a then 1 else 0
  · calc
      _ = ∑ a : Token k, ∑ b : Token k, if D.baseCol b < D.baseCol (base k x a) then 1 else 0 := by
        apply sum_congr rfl
        intro a _
        exact Equiv.sum_comp (base k x) (fun b => if D.baseCol b < D.baseCol (base k x a) then (1:ℕ) else 0)
      _ = _ := Equiv.sum_comp (base k x) (fun a => ∑ b : Token k, if D.baseCol b < D.baseCol a then (1:ℕ) else 0)
  · apply sum_congr rfl
    rintro ⟨v,i⟩ _
    apply sum_congr rfl
    rintro ⟨w,j⟩ _
    simp

private theorem marked_forward {a b : Token k} (h : E.marked a b) :
    D.rowKeys false a < D.rowKeys false b := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact E.forward e

private theorem no_both {a b : Token k} (h : E.marked a b) : ¬ E.marked b a :=
  fun r => (not_lt_of_gt (E.marked_forward h)) (E.marked_forward r)

private theorem marked_sum (w : Token k → Token k → ℕ) :
    (∑ a, ∑ b, if E.marked a b then w a b else 0) =
      ∑ e : Fin m, w (E.site (e,false)) (E.site (e,true)) := by
  classical
  have pointwise (a b : Token k) :
      (if E.marked a b then w a b else 0) =
        ∑ e : Fin m, if a=E.site (e,false) ∧ b=E.site (e,true) then w a b else 0 := by
    by_cases h : E.marked a b
    · obtain ⟨e,ha,hb⟩ := h
      rw [if_pos ⟨e,ha,hb⟩,Finset.sum_eq_single e]
      · exact (if_pos ⟨ha,hb⟩).symm
      · intro e' _ ne
        rw [if_neg]
        intro eq
        exact ne (congrArg Prod.fst (E.site.injective (eq.1.symm.trans ha)))
      · simp
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun e _ => ?_).symm
      exact if_neg fun eq => h ⟨e,eq⟩
  simp_rw [pointwise]
  have rearrange (a : Token k) :
      (∑ b : Token k, ∑ e : Fin m, if a=E.site (e,false) ∧ b=E.site (e,true) then w a b else 0) =
       ∑ e : Fin m, ∑ b : Token k, if a=E.site (e,false) ∧ b=E.site (e,true) then w a b else 0 := sum_comm
  simp_rw [rearrange]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp only [ite_and]
  rw [show (∑ b : Token k, ∑ a : Token k,
       if a=E.site (e,false) then if b=E.site (e,true) then w a b else 0 else 0) =
       ∑ b : Token k, if b=E.site (e,true) then w (E.site (e,false)) b else 0 by
      apply sum_congr rfl
      intro b _
      simp only [sum_ite_eq',mem_univ,if_true]]
  simp

private def markedCol (x : V → Bool) (a b : Token k) : ℕ :=
    if E.marked a b then if colInv (D:=D) x a b then 1 else 0 else 0
private def reverseCol (x : V → Bool) (a b : Token k) : ℕ :=
    if E.marked b a then if colInv (D:=D) x a b then 1 else 0 else 0

private theorem markedCol_sum (x : V → Bool) :
    (∑ a, ∑ b, E.markedCol x a b) = E.violations x := by
  unfold markedCol violations
  rw [E.marked_sum]
  apply sum_congr rfl
  intro e _
  simp only [colInv,E.interaction]

private theorem markedTotal (x : V → Bool) :
    (∑ a, ∑ b, E.markedCol x a b) + (∑ a, ∑ b, E.reverseCol x a b) = m := by
  unfold markedCol reverseCol
  rw [E.marked_sum]
  rw [show (∑ a, ∑ b, if E.marked b a then if colInv (D:=D) x a b then 1 else 0 else 0) =
      ∑ b, ∑ a, if E.marked b a then if colInv (D:=D) x a b then 1 else 0 else 0 by exact sum_comm]
  rw [E.marked_sum, ←sum_add_distrib]
  have sumOne (e : Fin m) :
      (if colInv (D:=D) x (E.site (e,false)) (E.site (e,true)) then 1 else 0) +
      (if colInv (D:=D) x (E.site (e,true)) (E.site (e,false)) then 1 else 0) = 1 := by
    have ne : (E.site (e,false) : Token k) ≠ E.site (e,true) :=
      fun eq => by have h := congrArg Prod.snd (E.site.injective eq); simp at h
    have hn : D.baseCol (base k x (E.site (e,false))) ≠ D.baseCol (base k x (E.site (e,true))) :=
      fun eq => ne ((base k x).injective (D.colInjective eq))
    unfold colInv
    rcases lt_or_gt_of_ne hn with h|h
    · simp [h,not_lt_of_gt h]
    · simp [h,not_lt_of_gt h]
  simp_rw [sumOne]
  simp

private theorem same_patch (x : V → Bool) (a b : Token k) :
    sameLane (D:=D) x a b false + sameLane (D:=D) x a b true +
      (E.markedCol x a b + E.reverseCol x a b) =
    (if colInv (D:=D) x a b then 1 else 0) + 2*E.markedCol x a b := by
  unfold sameLane markedCol reverseCol
  by_cases c : colInv (D:=D) x a b
  · have ne : a ≠ b := by rintro rfl; exact (lt_irrefl _) c
    have h1 := E.second a b
    by_cases f : E.marked a b
    · have r := E.no_both f
      have hf := E.marked_forward f
      have hr : D.rowKeys true a < D.rowKeys true b :=
        h1.mpr (by simpa only [if_pos (Or.inl f : E.marked a b ∨ E.marked b a)] using hf)
      simp [c,f,r,hf,hr]
    · by_cases r : E.marked b a
      · have hr := not_lt_of_gt (E.marked_forward r)
        have hn : ¬ D.rowKeys true a < D.rowKeys true b := fun h => hr (by simpa only [if_pos (Or.inr r : E.marked a b ∨ E.marked b a)] using h1.mp h)
        simp [c,f,r,hr,hn]
      · have h2 : D.rowKeys true a < D.rowKeys true b ↔ D.rowKeys false b < D.rowKeys false a := by
          simpa [f,r] using h1
        rcases lt_or_gt_of_ne (fun h => ne ((D.rowKeys false).injective h)) with h|h
        · simp [c,f,r,h,not_lt_of_gt h,h2]
        · simp [c,f,r,h,not_lt_of_gt h,h2]
  · simp [c]

private def sameCount (x : V → Bool) : ℕ :=
  ∑ a : Token k, ∑ b : Token k, (sameLane (D:=D) x a b false + sameLane (D:=D) x a b true)

private theorem sameCount_identity (x : V → Bool) :
    sameCount (D:=D) x + m = colCount (D:=D) x + 2*E.violations x := by
  have h := Finset.sum_congr rfl fun a (_ : a∈univ) =>
    Finset.sum_congr rfl fun b (_ : b∈univ) => E.same_patch x a b
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  unfold sameCount colCount
  conv_lhs => arg 2; rw [←E.markedTotal x]
  rw [←E.markedCol_sum x]
  simp only [Finset.sum_add_distrib]
  exact h

private theorem column_twins (x : V → Bool) (a b : Token k) (u w : Bool) (h : u=w ∨ u=false ∧ w=true) :
    D.colKey (straight k x (.inl (b,w))) < D.colKey (straight k x (.inl (a,u))) ↔ colInv (D:=D) x a b := by
  simp only [straight_left]
  by_cases ab : a=b
  · subst b
    have g : group k (.inl (base k x a,w)) = group k (.inl (base k x a,u)) := rfl
    simp only [col_iff_of_group_eq D g,colInv,lt_self_iff_false]
    rcases h with rfl|⟨rfl,rfl⟩ <;> simp [lane]
  · have g : group k (.inl (base k x b,w)) ≠ group k (.inl (base k x a,u)) :=
      fun eq => ab (((base k x).injective eq).symm)
    exact col_iff_of_group_ne D g

private theorem twin_inversion (x : V → Bool) (a b : Token k) (u w : Bool) :
    D.inversion (straight k x) (.inl (a,u)) (.inl (b,w)) =
      if u=w then sameLane (D:=D) x a b u else if u=false then if colInv (D:=D) x a b then 1 else 0 else 0 := by
  have ff := column_twins (D:=D) x a b false false (Or.inl rfl)
  have ft := column_twins (D:=D) x a b false true (Or.inr ⟨rfl,rfl⟩)
  have tt := column_twins (D:=D) x a b true true (Or.inl rfl)
  cases u <;> cases w <;>
    simp only [Orders.inversion,sameLane,row_lane_iff,ff,ft,tt,row_false_lt_true,row_true_not_lt_false,
      Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,if_true,if_false]

private def toExtra (x : V → Bool) : ℕ :=
  ∑ a : Token k, ∑ u : Bool, ∑ v : V,
    if D.colKey (.inr v) < D.colKey (.inl (base k x a,u)) then 1 else 0

private theorem toExtra_constant (x : V → Bool) :
    toExtra (D:=D) x = toExtra (D:=D) (fun _ => false) := by
  unfold toExtra
  trans ∑ a : Token k, ∑ u : Bool, ∑ v : V, if D.colKey (.inr v) < D.colKey (.inl (a,u)) then 1 else 0
  · exact Equiv.sum_comp (base k x) (fun a => ∑ u : Bool, ∑ v : V, if D.colKey (.inr v) < D.colKey (.inl (a,u)) then (1:ℕ) else 0)
  · apply sum_congr rfl
    rintro ⟨v,i⟩ _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro w _
    exact if_congr (by simp) rfl rfl

private def extraPart : ℕ :=
  ∑ v : V, ∑ w : V, if D.rowKey (.inr v) < D.rowKey (.inr w) ∧
      D.colKey (.inr w) < D.colKey (.inr v) then 1 else 0

private theorem straight_split (x : V → Bool) :
    D.count (straight k x) = sameCount (D:=D) x + colCount (D:=D) x +
      toExtra (D:=D) x + extraPart (D:=D) := by
  unfold Orders.count
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have none (v : V) (a : Token k) (b : Bool) :
      D.inversion (straight k x) (.inr v) (.inl (a,b)) = 0 := by
    simp only [Orders.inversion,row_extra_not_lt_left,false_and,if_false]
  have ext (a : Token k) (b : Bool) (v : V) :
      D.inversion (straight k x) (.inl (a,b)) (.inr v) =
        if D.colKey (.inr v) < D.colKey (.inl (base k x a,b)) then 1 else 0 := by
    simp only [Orders.inversion,row_left_lt_extra,straight_left,straight_right,true_and]
  have twins :
      (∑ a : Token k, ∑ b : Bool, ∑ c : Token k, ∑ d : Bool,
        D.inversion (straight k x) (.inl (a,b)) (.inl (c,d))) =
        sameCount (D:=D) x + colCount (D:=D) x := by
    unfold sameCount colCount
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [sum_comm,←sum_add_distrib]
    apply sum_congr rfl
    intro c _
    simp only [sum_bool_nat,twin_inversion,if_true,if_false, Bool.false_eq_true,Bool.true_eq_false,zero_add]
    omega
  have extras (v w : V) :
      D.inversion (straight k x) (.inr v) (.inr w) =
        if D.rowKey (.inr v) < D.rowKey (.inr w) ∧ D.colKey (.inr w) < D.colKey (.inr v)
        then 1 else 0 := by
    unfold Orders.inversion
    exact if_congr (by simp only [straight_right]) rfl rfl
  simp only [none,ext,extras,sum_const_zero,zero_add,sum_add_distrib,twins]
  rfl

theorem count_run (x : V → Bool) :
    D.count (run k x) = D.count (run k (fun _ => false)) + 2*E.violations x := by
  rw [count_run_eq_straight,count_run_eq_straight,straight_split,straight_split]
  have h := E.sameCount_identity x
  have h0 := E.sameCount_identity (fun _ => false)
  have zero : E.violations (fun _ => false) = 0 := by simp [violations]
  rw [colCount_constant x] at h
  rw [zero,mul_zero,add_zero] at h0
  rw [colCount_constant x,toExtra_constant x]
  omega

theorem qPermanent_graph {R : Type*} [CommSemiring R] (q : R) :
    D.qPermanent q = q^(D.count (run k (fun _ => false))) *
      ∑ x : V → Bool, (q^2)^(E.violations x) := by
  rw [D.qPermanent_matches,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [E.count_run,pow_add,pow_mul]

theorem weightedPermanent_graph {R : Type*} [CommSemiring R] (q : R) (w : V → R) :
    D.weightedPermanent q w = q^(D.count (run k (fun _ => false))) *
      ∑ x : V → Bool, (q^2)^(E.violations x) * ∏ v : V, if x v then w v else 1 := by
  rw [D.weighted_matches,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [E.count_run,pow_add,pow_mul,mul_assoc]

end Edges
end
end QLineBoard
