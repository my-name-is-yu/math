import Core.QLineSwapPhase

/-! The edge replacement realizes the activities `1 + I` and `1 - I`. -/

namespace QLineSwap
open Finset

noncomputable section

def firstPerm : Equiv.Perm (Fin 5) := Equiv.ofBijective firstUsed (by decide)
def secondPerm : Equiv.Perm (Fin 5) := Equiv.ofBijective secondUsed (by decide)

def firstProfile (m : Bool) : Equiv.Perm (Fin 5) := (rowOrder m).trans firstPerm
def secondProfile (m : Bool) : Equiv.Perm (Fin 5) := (rowOrder m).trans secondPerm

@[simp] theorem firstProfile_root (m : Bool) : firstProfile m 0 = 1 :=
  (local_ports m).2.2.2.1
@[simp] theorem secondProfile_root (m : Bool) : secondProfile m 0 = 1 :=
  (local_ports m).2.2.2.2
@[simp] theorem unusedProfile_root (m : Bool) : rowOrder m 0 = 0 :=
  (local_ports m).1

theorem usedProfiles_distinct (m : Bool) : firstProfile m ≠ secondProfile m := by
  intro e
  have h := Equiv.congr_fun e ((rowOrder m).symm 1)
  change firstUsed (rowOrder m ((rowOrder m).symm 1)) =
    secondUsed (rowOrder m ((rowOrder m).symm 1)) at h
  simp only [Equiv.apply_symm_apply] at h
  exact (by decide : firstUsed 1 ≠ secondUsed 1) h

def profiles (m used : Bool) : Finset (Equiv.Perm (Fin 5)) :=
  if used then {firstProfile m, secondProfile m} else {rowOrder m}

theorem mem_profiles (m used : Bool) (q : Equiv.Perm (Fin 5)) :
    q ∈ profiles m used ↔ localLegal m q ∧ (q 0 ≠ 0 ↔ used = true) := by
  have h := local_legal_iff m q
  have h' : localLegal m q ↔
      q = rowOrder m ∨ q = firstProfile m ∨ q = secondProfile m := by
    rw [h]
    simp only [Equiv.ext_iff, funext_iff]
    rfl
  cases used
  · simp only [profiles, Bool.false_eq_true, if_false, mem_singleton, iff_false,
      not_ne_iff, h']
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, unusedProfile_root m⟩
    · rintro ⟨(rfl | rfl | rfl), h⟩
      · rfl
      · simp at h
      · simp at h
  · simp only [profiles, if_true, mem_insert, mem_singleton, iff_true, h']
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    · rintro ⟨(rfl | rfl | rfl), h⟩
      · simp at h
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem profile_root (m used : Bool) (q : Equiv.Perm (Fin 5))
    (hq : q ∈ profiles m used) : q 0 = if used then 1 else 0 := by
  cases used
  · simp only [profiles, Bool.false_eq_true, if_false, mem_singleton] at hq
    simp [hq]
  · simp only [profiles, if_true, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp

variable {n : ℕ}

local instance {α β : Type*} [Fintype α] [Fintype β] {A : α → β → Prop} :
    Fintype (Matching A) := Fintype.ofFinite _

abbrev Fiber {A : Fin n → Fin n → Prop} (a b : Fin n) (m : Bool) (p : Matching A) :=
  ↥(profiles m (decide (p.val a = b)))

def liftMatching (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (x : (p : Matching A) × Fiber a b m p) : Matching (expanded A a b m) := by
  let p := x.1
  let q := x.2.val
  have h := (mem_profiles m (decide (p.val a = b)) q).mp x.2.property
  by_cases hp : p.val a = b
  · have hz : q 0 ≠ 0 := h.2.mpr (decide_eq_true hp)
    have hl (r : Fin 5) : localBoard m r (q r) :=
      (h.1.2 r).resolve_right (fun ⟨e, he⟩ => hz (e ▸ he))
    exact ⟨liftUsed a b p.val hp q, lift_used_supported A a b m p hp q hl⟩
  · have hz : q 0 = 0 := not_ne_iff.mp fun hq => hp (of_decide_eq_true (h.2.mp hq))
    exact ⟨liftUnused p.val q hz, lift_unused_supported A a b m p hp q hz h.1⟩

theorem liftMatching_used (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) (hp : p.val a = b) :
    (liftMatching A a b m ⟨p, q⟩).val = liftUsed a b p.val hp q.val := by
  simp [liftMatching, hp]

theorem liftMatching_unused (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) (hp : p.val a ≠ b) :
    ∃ hq : q.val 0 = 0, (liftMatching A a b m ⟨p, q⟩).val = liftUnused p.val q.val hq := by
  have hq := profile_root m _ _ q.property
  simp [hp] at hq
  exact ⟨hq, by simp [liftMatching, hp]⟩

theorem liftMatching_marker (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) :
    (liftMatching A a b m ⟨p, q⟩).val (.inl a) = place b 1 ↔ p.val a = b := by
  by_cases hp : p.val a = b
  · have hq := profile_root m _ _ q.property
    simp [hp] at hq
    rw [liftMatching_used A a b m p q hp, ← place_zero a, liftUsed_local, hq]
    simp [hp]
  · obtain ⟨hq, eq⟩ := liftMatching_unused A a b m p q hp
    simp [eq, hp, place]

theorem liftMatching_old (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) (i : Fin n) (hi : i ≠ a) :
    (liftMatching A a b m ⟨p, q⟩).val (.inl i) = .inl (p.val i) := by
  by_cases hp : p.val a = b
  · simp [liftMatching_used A a b m p q hp, liftUsed_old _ _ _ _ _ _ hi]
  · obtain ⟨hq, eq⟩ := liftMatching_unused A a b m p q hp
    simp [eq]

theorem liftMatching_shadow (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) (i : Shadow) :
    (liftMatching A a b m ⟨p, q⟩).val (.inr i) = place b (q.val i) := by
  by_cases hp : p.val a = b
  · rw [liftMatching_used A a b m p q hp, ← place_shadow a i, liftUsed_local]
  · obtain ⟨hq, eq⟩ := liftMatching_unused A a b m p q hp
    simp [eq, liftUnused_shadow _ _ _ b]

theorem liftMatching_inj (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) :
    Function.Injective (liftMatching A a b m) := by
  intro ⟨p, q⟩ ⟨p', q'⟩ h
  have he := congrArg Subtype.val h
  have hs : p.val a = b ↔ p'.val a = b := by
    rw [← liftMatching_marker A a b m p q, ← liftMatching_marker A a b m p' q', h]
  have e : p = p' := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hrow := Equiv.congr_fun he (.inl i)
    by_cases hi : i = a
    · subst i
      by_cases hp : p.val a = b
      · exact hp.trans (hs.mp hp).symm
      · obtain ⟨_, eq⟩ := liftMatching_unused A a b m p q hp
        obtain ⟨_, eq'⟩ := liftMatching_unused A a b m p' q' (fun e => hp (hs.mpr e))
        rw [eq, eq', liftUnused_old, liftUnused_old] at hrow
        exact Sum.inl.inj hrow
    · rw [liftMatching_old A a b m p q i hi, liftMatching_old A a b m p' q' i hi] at hrow
      exact Sum.inl.inj hrow
  subst p'
  congr 1
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i = 0
  · subst i
    rw [profile_root m _ _ q.property, profile_root m _ _ q'.property]
  · have hrow := Equiv.congr_fun he (.inr ⟨i, hi⟩)
    rw [liftMatching_shadow, liftMatching_shadow] at hrow
    exact place_injective b hrow

theorem liftMatching_surj (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) : Function.Surjective (liftMatching A a b m) := by
  classical
  intro y
  by_cases hy : ∃ c : Shadow, y.val (.inl a) = .inr c
  · obtain ⟨p, hp, q, hq, eq⟩ := matching_used_split A a b m edge y hy
    have hl : localLegal m q := ⟨fun _ _ h => q.injective h, fun r => Or.inl (hq r)⟩
    have hz : q 0 ≠ 0 := by
      intro h
      have h' := hq 0
      rw [h] at h'
      exact no_original_edge m h'
    have hmem : q ∈ profiles m (decide (p.val a = b)) :=
      (mem_profiles m _ q).mpr ⟨hl, by simp [hz, hp]⟩
    refine ⟨⟨p, ⟨q, hmem⟩⟩, Subtype.ext ?_⟩
    rw [liftMatching_used A a b m p ⟨q, hmem⟩ hp]
    exact eq.symm
  · obtain ⟨p, hp, q, hq, hl, eq⟩ := matching_unused_split A a b m y hy
    have hmem : q ∈ profiles m (decide (p.val a = b)) :=
      (mem_profiles m _ q).mpr ⟨hl, by simp [hq, hp]⟩
    refine ⟨⟨p, ⟨q, hmem⟩⟩, Subtype.ext ?_⟩
    obtain ⟨_, he⟩ := liftMatching_unused A a b m p ⟨q, hmem⟩ hp
    exact he.trans eq.symm

def liftEquiv (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) (edge : A a b) :
    ((p : Matching A) × Fiber a b m p) ≃ Matching (expanded A a b m) :=
  Equiv.ofBijective (liftMatching A a b m)
    ⟨liftMatching_inj A a b m, liftMatching_surj A a b m edge⟩

def collapse (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) (edge : A a b) :
    Matching (expanded A a b m) → Matching A :=
  fun y => ((liftEquiv A a b m edge).symm y).1

theorem collapse_marker (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool) (edge : A a b)
    (y : Matching (expanded A a b m)) :
    y.val (.inl a) = place b 1 ↔ (collapse A a b m edge y).val a = b := by
  obtain ⟨⟨p, q⟩, rfl⟩ := (liftEquiv A a b m edge).surjective y
  have e : collapse A a b m edge ((liftEquiv A a b m edge) ⟨p, q⟩) = p := by
    simp [collapse]
  rw [e]
  exact liftMatching_marker A a b m p q


def scale (m : Bool) : ℂ := if m then Complex.I else 1
def activity (m : Bool) : ℂ := if m then 1 - Complex.I else 1 + Complex.I

private theorem i_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
  norm_num

private theorem i_extra (a b k : ℕ) :
    Complex.I ^ (a + b + 4 * k) = Complex.I ^ a * Complex.I ^ b := by
  rw [pow_add, pow_add, pow_mul, i_four, one_pow, mul_one]

theorem liftMatching_phase (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (q : Fiber a b m p) :
    Complex.I ^ invSum (expandedPoint a b (liftMatching A a b m ⟨p, q⟩).val) =
      Complex.I ^ invSum (oldPoint p.val) *
        Complex.I ^ localCount q.val (!decide (p.val a = b)) := by
  by_cases h : p.val a = b
  · rw [liftMatching_used A a b m p q h, used_inv]
    simpa [h] using i_extra (invSum (oldPoint p.val)) (localCount q.val false)
      (∑ r : Other a, crossing (oldPoint p.val r) (oldPoint p.val a))
  · obtain ⟨hq, eq⟩ := liftMatching_unused A a b m p q h
    obtain ⟨k, hk⟩ := unused_inv a b p.val q.val hq
    rw [eq, hk]
    simpa [h] using i_extra (invSum (oldPoint p.val)) (localCount q.val true) k

theorem profile_sum (m used : Bool) :
    (∑ q ∈ profiles m used, Complex.I ^ localCount q (!used)) =
      scale m * (if used then activity m else 1) := by
  have hc := local_count m
  have h₀ : localCount (rowOrder m) true = (if m then 1 else 0) := hc.1
  have h₁ : localCount (firstProfile m) false = (if m then 5 else 4) := hc.2.1
  have h₂ : localCount (secondProfile m) false = (if m then 4 else 5) := hc.2.2
  cases used
  · simp [profiles, h₀, scale]
  · rw [show profiles m true = {firstProfile m, secondProfile m} by rfl]
    rw [sum_insert (by simpa using usedProfiles_distinct m), sum_singleton]
    change Complex.I ^ localCount (firstProfile m) false +
      Complex.I ^ localCount (secondProfile m) false = scale m * activity m
    have i_five : Complex.I ^ 5 = Complex.I := by
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, i_four, one_mul]
    rw [h₁, h₂]
    cases m
    · simp [scale, activity, i_five]
    · simp [scale, activity, i_five, mul_sub, Complex.I_mul_I]

/-- Edge replacement with arbitrary weights pulled back along the old matching.
The new root-to-first-shadow edge carries exactly the old edge's use predicate. -/
theorem weighted_replacement (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) (W : Matching A → ℂ) :
    (∑ y : Matching (expanded A a b m),
      Complex.I ^ invSum (expandedPoint a b y.val) * W (collapse A a b m edge y)) =
      scale m * ∑ p : Matching A,
        Complex.I ^ invSum (oldPoint p.val) * W p *
          (if p.val a = b then activity m else 1) := by
  classical
  let f (y : Matching (expanded A a b m)) :=
    Complex.I ^ invSum (expandedPoint a b y.val) * W (collapse A a b m edge y)
  let e := liftEquiv A a b m edge
  change (∑ y, f y) = _
  rw [← Fintype.sum_equiv e (f ∘ e) f (fun _ => rfl), Fintype.sum_sigma, Finset.mul_sum]
  apply Fintype.sum_congr
  intro p
  have term (q : Fiber a b m p) :
      f (e ⟨p, q⟩) = (Complex.I ^ invSum (oldPoint p.val) * W p) *
        Complex.I ^ localCount q.val (!decide (p.val a = b)) := by
    have h : collapse A a b m edge (e ⟨p, q⟩) = p := by simp [collapse, e]
    dsimp only [f]
    rw [h]
    change Complex.I ^ invSum (expandedPoint a b (liftMatching A a b m ⟨p, q⟩).val) * W p = _
    rw [liftMatching_phase]
    ring
  simp only [Function.comp_apply, term, ← Finset.mul_sum]
  rw [← Finset.sum_subtype (profiles m (decide (p.val a = b))) (fun _ => Iff.rfl)
    (fun q => Complex.I ^ localCount q (!decide (p.val a = b))), profile_sum]
  by_cases hp : p.val a = b <;> simp [hp] <;> ring


end
end QLineSwap
