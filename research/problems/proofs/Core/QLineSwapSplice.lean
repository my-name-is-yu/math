import Core.QLineSwapActivity
import Core.Cumulant

/-! The four-line replacement on ordinary finite 0–1 boards. -/

namespace QLineSwap
open Finset

variable {n : ℕ}

noncomputable instance (priority := 100) matchingFintype {α β : Type*} [Fintype α] [Fintype β]
    {A : α → β → Prop} : Fintype (Matching A) := Fintype.ofFinite _

/-- Consecutive position in the linear order, with the inserted block after the root. -/
def compact (a : Fin n) : Line n → Fin (n + 4)
  | .inl r => ⟨if a < r then r.val + 4 else r.val, by split <;> omega⟩
  | .inr r => ⟨a.val + r.val.val, by omega⟩

theorem compact_lt (a : Fin n) (x y : Line n) :
    compact a x < compact a y ↔ rank a x < rank a y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change (if a < x then x.val + 4 else x.val) <
          (if a < y then y.val + 4 else y.val) ↔ 5 * x.val < 5 * y.val
      split <;> split <;> omega
    | inr y =>
      have hn : y.val.val ≠ 0 := fun h => y.property (Fin.ext h)
      change (if a < x then x.val + 4 else x.val) < a.val + y.val.val ↔
        5 * x.val < 5 * a.val + y.val.val
      split <;> omega
  | inr x =>
    cases y with
    | inl y =>
      change a.val + x.val.val < (if a < y then y.val + 4 else y.val) ↔
        5 * a.val + x.val.val < 5 * y.val
      split <;> omega
    | inr y =>
      change a.val + x.val.val < a.val + y.val.val ↔
        5 * a.val + x.val.val < 5 * a.val + y.val.val
      omega

theorem compact_injective (a : Fin n) : Function.Injective (compact a) := by
  intro x y h
  apply rank_injective a
  rcases lt_trichotomy (rank a x) (rank a y) with hxy | hxy | hyx
  · exact ((compact_lt a x y).mpr hxy).ne h |>.elim
  · exact hxy
  · exact ((compact_lt a y x).mpr hyx).ne h.symm |>.elim

def uncompact (a : Fin n) (r : Fin (n + 4)) : Line n :=
  if h : r.val ≤ a.val then .inl ⟨r.val, by omega⟩
  else if h' : r.val ≤ a.val + 4 then
    .inr ⟨⟨r.val - a.val, by omega⟩, fun e => by
      have he := congrArg Fin.val e
      simp at he
      omega⟩
  else .inl ⟨r.val - 4, by omega⟩

theorem compact_uncompact (a : Fin n) (r : Fin (n + 4)) :
    compact a (uncompact a r) = r := by
  unfold uncompact
  split
  · apply Fin.ext
    change (if a.val < r.val then r.val + 4 else r.val) = r.val
    split <;> omega
  · split
    · apply Fin.ext
      change a.val + (r.val - a.val) = r.val
      omega
    · apply Fin.ext
      change (if a.val < r.val - 4 then r.val - 4 + 4 else r.val - 4) = r.val
      split <;> omega

def physical (a : Fin n) : Line n ≃ Fin (n + 4) where
  toFun := compact a
  invFun := uncompact a
  left_inv x := compact_injective a (compact_uncompact a (compact a x))
  right_inv := compact_uncompact a

def splice (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) :
    Fin (n + 4) → Fin (n + 4) → Prop :=
  fun r c => expanded A a b m ((physical a).symm r) ((physical b).symm c)

instance (A : Fin n → Fin n → Prop) [DecidableRel A] (a b : Fin n) (m : Bool) :
    DecidableRel (splice A a b m) :=
  fun _ _ => inferInstanceAs (Decidable (expanded A a b m _ _))

def liftMark (a b : Fin n) (x : Fin n × Fin n) : Fin (n + 4) × Fin (n + 4) :=
  (physical a (.inl x.1),
    physical b (if x.1 = a ∧ x.2 = b then place b 1 else .inl x.2))

theorem liftMark_eq (a b : Fin n) :
    liftMark a b (a, b) = (physical a (.inl a), physical b (place b 1)) := by simp [liftMark]

theorem liftMark_ne (a b r c : Fin n) (h : ¬ (r = a ∧ c = b)) :
    liftMark a b (r, c) = (physical a (.inl r), physical b (.inl c)) := by simp [liftMark, h]

private theorem marker_edge (m : Bool) : localBoard m 0 1 := by cases m <;> decide

theorem splice_supported (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (r c : Fin n) (h : A r c) :
    splice A a b m (liftMark a b (r, c)).1 (liftMark a b (r, c)).2 := by
  by_cases he : r = a ∧ c = b
  · obtain ⟨hr, hc⟩ := he
    subst r
    subst c
    rw [liftMark_eq]
    change expanded A a b m ((physical a).symm (physical a (.inl a)))
      ((physical b).symm (physical b (place b 1)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← place_zero a, expanded_local]
    exact marker_edge m
  · simp [liftMark_ne a b r c he, splice, expanded, h, he]

private theorem filter_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (e.symm x))).card = (univ.filter P).card := by
  classical
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext x
  simp

theorem splice_degree (A : Fin n → Fin n → Prop) [DecidableRel A] (a b : Fin n) (m : Bool)
    (edge : A a b) (h : Degree A 3) : Degree (splice A a b m) 3 := by
  classical
  have he := expanded_degree A a b m edge h
  constructor
  · intro r
    calc
      (univ.filter (splice A a b m r)).card =
          (univ.filter (expanded A a b m ((physical a).symm r))).card :=
        filter_reindex (physical b) (expanded A a b m ((physical a).symm r))
      _ ≤ 3 := he.1 _
  · intro c
    calc
      (univ.filter fun r => splice A a b m r c).card =
          (univ.filter fun r => expanded A a b m r ((physical b).symm c)).card :=
        filter_reindex (physical a) (fun r => expanded A a b m r ((physical b).symm c))
      _ ≤ 3 := he.2 _

noncomputable def physicalMatching (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) :
    Matching (expanded A a b m) ≃ Matching (splice A a b m) where
  toFun p := ⟨(physical a).symm.trans (p.val.trans (physical b)), by
    intro r
    simpa [splice] using p.property ((physical a).symm r)⟩
  invFun p := ⟨(physical a).trans (p.val.trans (physical b).symm), by
    intro r
    simpa [splice] using p.property ((physical a) r)⟩
  left_inv p := by ext r; simp
  right_inv p := by ext r; simp

@[simp] theorem physicalMatching_apply (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching (expanded A a b m)) (r : Line n) :
    (physicalMatching A a b m p).val (physical a r) = physical b (p.val r) := by
  change physical b (p.val ((physical a).symm (physical a r))) = _
  simp

theorem physical_phase (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching (expanded A a b m)) :
    invSum (oldPoint (physicalMatching A a b m p).val) =
      invSum (expandedPoint a b p.val) := by
  rw [← invSum_relabel (physical a) (oldPoint (physicalMatching A a b m p).val)]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  simp only [Function.comp_apply, oldPoint, physicalMatching_apply, inv, expandedPoint]
  change
    (if compact a i < compact a j ∧ compact b (p.val j) < compact b (p.val i) then 1 else 0) =
      (if rank a i < rank a j ∧ rank b (p.val j) < rank b (p.val i) then 1 else 0)
  simp only [compact_lt]

noncomputable def spliceCollapse (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) : Matching (splice A a b m) → Matching A :=
  fun p => collapse A a b m edge ((physicalMatching A a b m).symm p)

private theorem liftMatching_old_edge (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) (r c : Fin n) (hn : ¬ (r = a ∧ c = b)) :
    (liftMatching A a b m ⟨p, q⟩).val (.inl r) = .inl c ↔ p.val r = c := by
  by_cases hr : r = a
  · subst r
    by_cases hp : p.val a = b
    · have hq := profile_root m _ _ q.property
      have hc : b ≠ c := fun e => hn ⟨rfl, e.symm⟩
      simp [hp] at hq
      rw [liftMatching_used A a b m p q hp, ← place_zero a, liftUsed_local, hq]
      simp [hp, hc, place]
    · obtain ⟨_, he⟩ := liftMatching_unused A a b m p q hp
      simp [he]
  · simp [liftMatching_old A a b m p q r hr]

theorem splice_mark_iff (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) (p : Matching (splice A a b m)) (r c : Fin n) :
    p.val (liftMark a b (r, c)).1 = (liftMark a b (r, c)).2 ↔
      (spliceCollapse A a b m edge p).val r = c := by
  obtain ⟨p, rfl⟩ := (physicalMatching A a b m).surjective p
  obtain ⟨⟨p, q⟩, rfl⟩ := (liftEquiv A a b m edge).surjective p
  have he : spliceCollapse A a b m edge
      (physicalMatching A a b m (liftEquiv A a b m edge ⟨p, q⟩)) = p := by
    simp [spliceCollapse, collapse]
  rw [he]
  by_cases hn : r = a ∧ c = b
  · obtain ⟨hr, hc⟩ := hn
    subst r
    subst c
    rw [liftMark_eq]
    simp only [physicalMatching_apply, (physical b).injective.eq_iff]
    exact liftMatching_marker A a b m p q
  · rw [liftMark_ne a b r c hn]
    simp only [physicalMatching_apply, (physical b).injective.eq_iff]
    exact liftMatching_old_edge A a b m p q r c hn

noncomputable def weightedValue (A : Fin n → Fin n → Prop) (W : Matching A → ℂ) : ℂ :=
  ∑ p : Matching A, Complex.I ^ invSum (oldPoint p.val) * W p

theorem splice_weighted (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) (W : Matching A → ℂ) :
    weightedValue (splice A a b m) (W ∘ spliceCollapse A a b m edge) =
      scale m * weightedValue A (fun p => W p * (if p.val a = b then activity m else 1)) := by
  unfold weightedValue
  let f (p : Matching (splice A a b m)) :=
    Complex.I ^ invSum (oldPoint p.val) * W (spliceCollapse A a b m edge p)
  let e := physicalMatching A a b m
  change (∑ y, f y) = _
  rw [← Fintype.sum_equiv e (f ∘ e) f (fun _ => rfl)]
  have h (p : Matching (expanded A a b m)) :
      (f ∘ e) p = Complex.I ^ invSum (expandedPoint a b p.val) * W (collapse A a b m edge p) := by
    simp [f, e, physical_phase, spliceCollapse]
  simp_rw [h]
  rw [weighted_replacement A a b m edge W]
  congr 1
  exact Fintype.sum_congr _ _ (fun _ => mul_assoc _ _ _)


theorem invSum_old_eq_countInv (p : Equiv.Perm (Fin n)) :
    invSum (oldPoint p) = IntercyclicPin.countInv p := by
  unfold invSum IntercyclicPin.countInv IntercyclicPin.sw
  apply Fintype.sum_congr
  intro i
  simp [oldPoint, inv]

/-- Binary-board evaluation in the ordinary full permutation sum. -/
theorem weightedValue_eq_qperm (A : Fin n → Fin n → Prop) [DecidableRel A]
    (W : Equiv.Perm (Fin n) → ℂ) :
    weightedValue A (fun p => W p.val) =
      ∑ p : Equiv.Perm (Fin n), Complex.I ^ IntercyclicPin.countInv p * W p *
        ∏ r, if A r (p r) then (1 : ℂ) else 0 := by
  classical
  unfold weightedValue
  simp_rw [invSum_old_eq_countInv]
  have hs := Finset.sum_subtype (F := matchingFintype (A := A))
    (univ.filter fun p : Equiv.Perm (Fin n) => ∀ r, A r (p r))
    (fun _ => by simp) (fun p => Complex.I ^ IntercyclicPin.countInv p * W p)
  rw [← hs, Finset.sum_filter]
  apply Fintype.sum_congr
  intro p
  by_cases hp : ∀ r, A r (p r)
  · simp [hp]
  · push Not at hp
    obtain ⟨r, hr⟩ := hp
    have hz : (∏ i, if A i (p i) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ r) (if_neg hr)
    simp [hz, show ¬ ∀ i, A i (p i) from fun h => hr (h r)]



theorem weightedValue_eq_D (A : Fin n → Fin n → Prop) [DecidableRel A] :
    weightedValue A (fun _ => 1) =
      Cumulant.D Complex.I (fun i j : Fin n => decide (i < j))
        (Matrix.of fun i j => if A i j then (1 : ℂ) else 0) := by
  calc
    weightedValue A (fun _ => 1) =
        ∑ p : Equiv.Perm (Fin n), Complex.I ^ IntercyclicPin.countInv p * (1 : ℂ) *
          ∏ r, if A r (p r) then (1 : ℂ) else 0 :=
      weightedValue_eq_qperm A (fun _ => 1)
    _ = _ := by
      unfold Cumulant.D
      apply Fintype.sum_congr
      intro p
      rw [← invSum_old_eq_countInv p, mul_one]
      simp only [Matrix.of_apply]
      congr 1
      unfold invSum Cumulant.invs
      simp [oldPoint, inv, Bool.and_eq_true]


end QLineSwap
