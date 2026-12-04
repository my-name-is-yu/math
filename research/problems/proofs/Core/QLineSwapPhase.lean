import Core.QLineSwapMatch

namespace QLineSwap
open Finset

abbrev Point := ℕ × ℕ

def inv (x y : Point) : ℕ := if x.1 < y.1 ∧ y.2 < x.2 then 1 else 0
def crossing (x y : Point) : ℕ := inv x y + inv y x
def invSum {α : Type*} [Fintype α] (f : α → Point) : ℕ :=
  ∑ r, ∑ s, inv (f r) (f s)

theorem invSum_relabel {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → Point) : invSum (f ∘ e) = invSum f := by
  unfold invSum
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  rfl

theorem invSum_split {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Point) (g : β → Point) :
    invSum (Sum.elim f g) =
      invSum f + invSum g + ∑ i, ∑ j, crossing (f i) (g j) := by
  simp_rw [invSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, crossing,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => inv (g j) (f i))]
  ac_rfl

variable {n : ℕ}

def oldPoint (p : Equiv.Perm (Fin n)) (r : Fin n) : Point := (r.val, (p r).val)
def expandedPoint (a b : Fin n) (p : Equiv.Perm (Line n)) (r : Line n) : Point :=
  (rank a r, rank b (p r))

private theorem inv_rescale (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    inv (5 * i.val, 5 * (p i).val) (5 * j.val, 5 * (p j).val) =
      inv (oldPoint p i) (oldPoint p j) := by
  simp [inv, oldPoint]

private theorem inv_block (a b : Fin n) (q : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    inv (5 * a.val + i.val, 5 * b.val + (q i).val)
        (5 * a.val + j.val, 5 * b.val + (q j).val) =
      inv (i.val, (q i).val) (j.val, (q j).val) := by
  simp [inv]

private theorem rank_old_lt_local (a r : Fin n) (i : Fin 5) (hr : r ≠ a) :
    rank a (.inl r) < rank a (place a i) ↔ r < a := by
  have hn : r.val ≠ a.val := fun h => hr (Fin.ext h)
  rw [rank_place]
  change 5 * r.val < 5 * a.val + i.val ↔ r.val < a.val
  omega

private theorem rank_local_lt_old (a r : Fin n) (i : Fin 5) :
    rank a (place a i) < rank a (.inl r) ↔ a < r := by
  rw [rank_place]
  change 5 * a.val + i.val < 5 * r.val ↔ a.val < r.val
  omega

private theorem rank_old_lt_shadow (a r : Fin n) (i : Shadow) :
    rank a (.inl r) < rank a (.inr i) ↔ r ≤ a := by
  have hn : i.val.val ≠ 0 := fun h => i.property (Fin.ext h)
  change 5 * r.val < 5 * a.val + i.val.val ↔ r.val ≤ a.val
  omega

private theorem rank_shadow_lt_old (a r : Fin n) (i : Shadow) :
    rank a (.inr i) < rank a (.inl r) ↔ a < r := by
  simpa using rank_local_lt_old a r i.val

private theorem split_old (p : Equiv.Perm (Fin n)) (a : Fin n) :
    invSum (oldPoint p) =
      invSum (fun r : Other a => oldPoint p r) +
        ∑ r : Other a, crossing (oldPoint p r) (oldPoint p a) := by
  classical
  let e := Equiv.sumCompl (· ≠ a)
  have h := invSum_relabel e (oldPoint p)
  have f : oldPoint p ∘ e =
      Sum.elim (fun r : Other a => oldPoint p r) (fun _ : {r : Fin n // ¬r ≠ a} => oldPoint p a) := by
    funext x
    cases x with
    | inl x => rfl
    | inr x =>
      have e : x.val = a := not_ne_iff.mp x.property
      change oldPoint p x.val = oldPoint p a
      exact congrArg (oldPoint p) e
  let : Unique {r : Fin n // ¬ r ≠ a} :=
    { default := ⟨a, by simp⟩
      uniq := fun x => Subtype.ext (not_ne_iff.mp x.property) }
  rw [f, invSum_split] at h
  simpa [invSum, inv, crossing] using h.symm

private theorem invSum_local_all (q : Equiv.Perm (Fin 5)) :
    invSum (fun i : Fin 5 => (i.val, (q i).val)) = localCount q false := by
  simp [invSum, inv, localCount]

private theorem invSum_local_shadow (q : Equiv.Perm (Fin 5)) :
    invSum (fun i : Shadow => (i.val.val, (q i).val)) = localCount q true := by
  unfold localCount invSum inv
  let p : Fin 5 → Prop := (· ≠ 0)
  have hs (f : Fin 5 → ℕ) (h : f 0 = 0) : ∑ x : Shadow, f x = ∑ x, f x := by
    have e := Fintype.sum_subtype_add_sum_subtype p f
    let : Unique {x : Fin 5 // ¬ p x} :=
      { default := ⟨0, by simp [p]⟩
        uniq := fun x => Subtype.ext (not_ne_iff.mp x.property) }
    have hz : (∑ x : {x : Fin 5 // ¬ p x}, f x) = 0 := by
      have hd : ((default : {x : Fin 5 // ¬ p x}).val) = 0 :=
        not_ne_iff.mp (default : {x : Fin 5 // ¬ p x}).property
      simpa [hd] using h
    rw [hz, add_zero] at e
    exact e
  have terms (r s : Fin 5) (hr : r ≠ 0) (hs' : s ≠ 0) :
      (if r.val < s.val ∧ (q s).val < (q r).val then (1 : ℕ) else 0) =
      (if r < s ∧ q s < q r ∧ (!true || decide (r ≠ 0 ∧ s ≠ 0)) then 1 else 0) := by
    simp [hr, hs']
  rw [← hs _ (by simp)]
  apply Fintype.sum_congr
  intro r
  rw [← hs _ (by simp)]
  exact Fintype.sum_congr _ _ (fun s => terms r s r.property s.property)

theorem used_inv (a b : Fin n) (p : Equiv.Perm (Fin n)) (hp : p a = b)
    (q : Equiv.Perm (Fin 5)) :
    invSum (expandedPoint a b (liftUsed a b p hp q)) =
      invSum (oldPoint p) + localCount q false +
        4 * (∑ r : Other a, crossing (oldPoint p r) (oldPoint p a)) := by
  let f := expandedPoint a b (liftUsed a b p hp q)
  let g (r : Fin 5) : Point := (5 * a.val + r.val, 5 * b.val + (q r).val)
  let h (r : Other a) : Point := (5 * r.val.val, 5 * (p r).val)
  have relabel : f ∘ splitUsed a = Sum.elim g h := by
    funext r
    cases r with
    | inl r => simp [f, g, expandedPoint]
    | inr r => simp [f, h, expandedPoint, liftUsed_old _ _ _ _ _ _ r.property, rank]
  have eq := invSum_relabel (splitUsed a) f
  rw [relabel, invSum_split] at eq
  change invSum f = _
  rw [← eq, split_old p a]
  have localEq : invSum g = localCount q false := by
    rw [← invSum_local_all q]
    exact Fintype.sum_congr _ _ (fun r => Fintype.sum_congr _ _ (inv_block a b q r))
  have oldEq : invSum h = invSum (fun r : Other a => oldPoint p r) :=
    Fintype.sum_congr _ _ (fun r => Fintype.sum_congr _ _ (fun s => inv_rescale p r s))
  have mix (r : Other a) (i : Fin 5) :
      crossing (g i) (h r) = crossing (oldPoint p r) (oldPoint p a) := by
    have hr := r.property
    have hc : p r ≠ b := fun e => hr (p.injective (e.trans hp.symm))
    have e₁ := rank_old_lt_local a r i hr
    have e₂ := rank_local_lt_old a r i
    have e₃ := rank_old_lt_local b (p r) (q i) hc
    have e₄ := rank_local_lt_old b (p r) (q i)
    rw [rank_place] at e₁ e₂ e₃ e₄
    simp only [rank] at e₁ e₂ e₃ e₄
    simp only [crossing, inv, g, h, oldPoint, hp, e₁, e₂, e₃, e₄]
    exact Nat.add_comm _ _
  simp_rw [localEq, oldEq, mix]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

theorem unused_inv (a b : Fin n) (p : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin 5)) (hq : q 0 = 0) :
    ∃ k, invSum (expandedPoint a b (liftUnused p q hq)) =
      invSum (oldPoint p) + localCount q true + 4 * k := by
  let f := expandedPoint a b (liftUnused p q hq)
  let g (r : Fin n) : Point := (5 * r.val, 5 * (p r).val)
  let h (r : Shadow) : Point := (5 * a.val + r.val.val, 5 * b.val + (q r).val)
  let K (r : Fin n) : ℕ :=
    (if r ≤ a ∧ b < p r then 1 else 0) + (if a < r ∧ p r ≤ b then 1 else 0)
  refine ⟨∑ r, K r, ?_⟩
  have relabel : f = Sum.elim g h := by
    funext r
    cases r with
    | inl r => simp [f, g, expandedPoint, rank]
    | inr r =>
      simp only [f, h, expandedPoint, liftUnused_shadow _ _ _ b, Sum.elim_inr, rank_place]
      rfl
  change invSum f = _
  rw [relabel, invSum_split]
  have oldEq : invSum g = invSum (oldPoint p) :=
    Fintype.sum_congr _ _ (fun r => Fintype.sum_congr _ _ (inv_rescale p r))
  have localEq : invSum h = localCount q true := by
    rw [← invSum_local_shadow q]
    exact Fintype.sum_congr _ _ (fun r => Fintype.sum_congr _ _
      (fun s => inv_block a b q r s))
  have mix (r : Fin n) (s : Shadow) : crossing (g r) (h s) = K r := by
    have hqs : q s ≠ 0 := fun e => s.property (q.injective (e.trans hq.symm))
    have e₁ := rank_old_lt_shadow a r s
    have e₂ := rank_shadow_lt_old a r s
    have e₃ := rank_old_lt_shadow b (p r) ⟨q s, hqs⟩
    have e₄ := rank_shadow_lt_old b (p r) ⟨q s, hqs⟩
    simp [rank] at e₁ e₂ e₃ e₄
    simp [crossing, inv, g, h, K, e₁, e₂, e₃, e₄]
  have card : Fintype.card Shadow = 4 := by decide
  simp_rw [oldEq, localEq, mix]
  congr 1
  simp [Finset.sum_const, card, ← Finset.mul_sum]

end QLineSwap
