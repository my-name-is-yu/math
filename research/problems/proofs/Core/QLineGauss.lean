import Core.Principle
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Inversion phases of independently switchable bipartite matching components. -/

namespace QLineGauss

open Equiv Finset BigOperators

variable {n : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

/-- A reference matching, with a row permutation switching each component to its other
matching. The switching permutation preserves the row component of every row. -/
structure ComponentChoices (n : ℕ) (V : Type*) where
  base : Perm (Fin n)
  owner : Fin n → V
  switch : Perm (Fin n)
  switch_owner : ∀ r, owner (switch r) = owner r

namespace ComponentChoices

variable (D : ComponentChoices n V)

/-- Apply the alternate row permutation precisely in selected components. -/
def flip (x : V → Bool) : Perm (Fin n) where
  toFun r := if x (D.owner r) then D.switch r else r
  invFun r := if x (D.owner r) then D.switch.symm r else r
  left_inv r := by
    by_cases h : x (D.owner r) = true <;> simp [h, D.switch_owner]
  right_inv r := by
    have howner : D.owner (D.switch.symm r) = D.owner r := by
      simpa using (D.switch_owner (D.switch.symm r)).symm
    by_cases h : x (D.owner r) = true <;> simp [h, howner]

def matching (x : V → Bool) : Perm (Fin n) :=
  D.base * D.flip x

def count (x : V → Bool) : ℕ :=
  (MarkedSign.invs (D.matching x)).card

def rowCount (r s : Fin n) (x : V → Bool) : ℤ :=
  if r < s ∧ D.matching x s < D.matching x r then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem count_eq_sum (x : V → Bool) :
    (D.count x : ℤ) = ∑ r, ∑ s, D.rowCount r s x := by
  simp only [count, MarkedSign.invs, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type,
    rowCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [Fintype V] [LinearOrder V] in
theorem rowCount_congr (r s : Fin n) {x y : V → Bool}
    (hr : x (D.owner r) = y (D.owner r)) (hs : x (D.owner s) = y (D.owner s)) :
    D.rowCount r s x = D.rowCount r s y := by
  simp only [rowCount, matching, Perm.mul_apply, flip, coe_fn_mk, hr, hs]
  rfl

def off : V → Bool := fun _ => false

def single (v : V) : V → Bool := fun u => decide (u = v)

def pair (v w : V) : V → Bool := fun u => decide (u = v ∨ u = w)

def bit (b : Bool) : ℤ := if b then 1 else 0

def constant : ℤ := D.count off

def linear (v : V) : ℤ := (D.count (single v) : ℤ) - D.constant

def mixed (v w : V) : ℤ :=
  (D.count (pair v w) : ℤ) + D.constant - D.count (single v) - D.count (single w)

private theorem expandPoint (f : (V → Bool) → ℤ) (v w : V)
    (hfg : ∀ x y, x v = y v → x w = y w → f x = f y) (x : V → Bool) :
    f x = f off + (∑ a, (f (single a) - f off) * bit (x a)) +
      ∑ a, ∑ b, if a < b then
        (f (pair a b) + f off - f (single a) - f (single b)) * (bit (x a) * bit (x b))
      else 0 := by
  classical
  wlog hvw : v ≤ w generalizing v w
  · exact this w v (fun x y a b => hfg x y b a) (le_of_not_ge hvw)
  let L (a : V) := (f (single a) - f off) * bit (x a)
  let M (a b : V) := (f (pair a b) + f off - f (single a) - f (single b)) *
    (bit (x a) * bit (x b))
  change f x = f off + (∑ a, L a) + ∑ a, ∑ b, if a < b then M a b else 0
  have nullSingle {a : V} (av : a ≠ v) (aw : a ≠ w) : f (single a) = f off :=
    hfg _ _ (by simp [single, off, Ne.symm av]) (by simp [single, off, Ne.symm aw])
  have nullLinear {a : V} (av : a ≠ v) (aw : a ≠ w) : L a = 0 := by
    simp [L, nullSingle av aw]
  have nullLeft {a b : V} (av : a ≠ v) (aw : a ≠ w) : M a b = 0 := by
    have aux : f (pair a b) = f (single b) :=
      hfg _ _ (by simp [pair, single, Ne.symm av]) (by simp [pair, single, Ne.symm aw])
    simp [M, aux, nullSingle av aw]
  have nullRight {a b : V} (bv : b ≠ v) (bw : b ≠ w) : M a b = 0 := by
    have aux : f (pair a b) = f (single a) :=
      hfg _ _ (by simp [pair, single, Ne.symm bv]) (by simp [pair, single, Ne.symm bw])
    simp [M, aux, nullSingle bv bw]
  have mixedSupport {a b : V} (hab : a < b) (hn : ¬ (a = v ∧ b = w)) : M a b = 0 := by
    by_cases av : a = v <;> by_cases aw : a = w <;>
      by_cases bv : b = v <;> by_cases bw : b = w
    all_goals first
      | exact nullLeft av aw
      | exact nullRight bv bw
      | exact False.elim (hn ⟨av, bw⟩)
      | exact False.elim (lt_irrefl _ (av ▸ bv ▸ hab))
      | exact False.elim (lt_irrefl _ (aw ▸ bw ▸ hab))
      | exact False.elim ((not_lt_of_ge hvw) (aw ▸ bv ▸ hab))
  have mixedSum : (∑ a, ∑ b, if a < b then M a b else 0) = if v < w then M v w else 0 := by
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single w]
      · intro b _ hb
        split
        · next h => exact mixedSupport h (fun hp => hb hp.2)
        · rfl
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      split
      · next h => exact mixedSupport h (fun hp => ha hp.1)
      · rfl
    · simp
  rw [mixedSum]
  rcases hvw.eq_or_lt with e | hvw
  · subst w
    rw [if_neg (lt_irrefl _), add_zero, Finset.sum_eq_single v]
    · cases h : x v
      · have hx : f x = f off := hfg _ _ h h
        simp [hx, L, bit, h]
      · have hx : f x = f (single v) := hfg _ _ (by simp [single, h]) (by simp [single, h])
        simp [hx, L, bit, h]
    · intro a _ ha
      exact nullLinear ha ha
    · simp
  · have linearSum : (∑ a, L a) = L v + L w := by
      calc
        _ = ∑ a, ((if a = v then L v else 0) + (if a = w then L w else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases av : a = v
          · subst a
            simp [hvw.ne]
          by_cases aw : a = w
          · subst a
            simp [av]
          simp [av, aw, nullLinear av aw]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [linearSum, if_pos hvw]
    cases hv : x v <;> cases hw : x w
    · have hx : f x = f off := hfg _ _ hv hw
      simp [hx, L, M, bit, hv, hw]
    · have hx : f x = f (single w) :=
        hfg _ _ (by simp [single, hv, hvw.ne]) (by simp [single, hw])
      simp [hx, L, M, bit, hv, hw]
    · have hx : f x = f (single v) :=
        hfg _ _ (by simp [single, hv]) (by simp [single, hw, hvw.ne.symm])
      simp [hx, L, M, bit, hv, hw]
    · have hx : f x = f (pair v w) :=
        hfg _ _ (by simp [pair, hv]) (by simp [pair, hw])
      simp [hx, L, M, bit, hv, hw]
      ring

private def quadraticEval (x : V → Bool) : ((V → Bool) → ℤ) →+ ℤ where
  toFun f := f off + (∑ a, (f (single a) - f off) * bit (x a)) +
    ∑ a, ∑ b, if a < b then
      (f (pair a b) + f off - f (single a) - f (single b)) * (bit (x a) * bit (x b))
    else 0
  map_zero' := by
    simp only [Pi.zero_apply, sub_self, zero_mul, sum_const_zero, add_zero]
    simp
  map_add' f g := by
    have unary (a : V) :
        ((f + g) (single a) - (f + g) off) * bit (x a) =
          (f (single a) - f off) * bit (x a) + (g (single a) - g off) * bit (x a) := by
      simp only [Pi.add_apply]
      ring
    have binary (a b : V) :
        (if a < b then ((f + g) (pair a b) + (f + g) off -
          (f + g) (single a) - (f + g) (single b)) * (bit (x a) * bit (x b)) else 0) =
        (if a < b then (f (pair a b) + f off -
          f (single a) - f (single b)) * (bit (x a) * bit (x b)) else 0) +
        (if a < b then (g (pair a b) + g off -
          g (single a) - g (single b)) * (bit (x a) * bit (x b)) else 0) := by
      split
      · simp only [Pi.add_apply]
        ring
      · simp
    simp only [unary, binary, Finset.sum_add_distrib]
    rw [Pi.add_apply]
    ac_rfl

theorem count_quadratic (x : V → Bool) :
    (D.count x : ℤ) = D.constant + (∑ v, D.linear v * bit (x v)) +
      ∑ v, ∑ w, if v < w then D.mixed v w * (bit (x v) * bit (x w)) else 0 := by
  let f (x : V → Bool) : ℤ := D.count x
  change f x = quadraticEval x f
  have decompose : f = ∑ r, ∑ s, D.rowCount r s := by
    funext x
    simpa only [Finset.sum_apply] using D.count_eq_sum x
  rw [decompose]
  simp only [Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  exact expandPoint (D.rowCount r s) (D.owner r) (D.owner s)
    (fun _ _ => D.rowCount_congr r s) x

omit [Fintype V] [LinearOrder V] in
private theorem flip_off : D.flip (off : V → Bool) = 1 := by
  ext r
  rfl

omit [Fintype V] in
private theorem flip_pair {v w : V} (h : v ≠ w) :
    D.flip (pair v w) = D.flip (single v) * D.flip (single w) := by
  ext r
  by_cases hw : D.owner r = w <;> by_cases hv : D.owner r = v
  · exact False.elim (h (hv.symm.trans hw))
  all_goals simp [flip, single, pair, D.switch_owner, hw, hv, h, Ne.symm h]

omit [Fintype V] in
private theorem sign_balance {v w : V} (h : v ≠ w) :
    (D.matching (pair v w)).sign * (D.matching off).sign =
      (D.matching (single v)).sign * (D.matching (single w)).sign := by
  simp only [matching, flip_pair D h, flip_off D, mul_one, map_mul]
  ac_rfl

omit [Fintype V] in
theorem mixed_even {v w : V} (h : v ≠ w) : Even (D.mixed v w) := by
  have s := congrArg (fun z : ℤˣ => (z : ℤ)) (D.sign_balance h)
  simp only [Units.val_mul, MarkedSign.sign_eq, ← pow_add] at s
  change (-1 : ℤ) ^ (D.count (pair v w) + D.count off) =
    (-1 : ℤ) ^ (D.count (single v) + D.count (single w)) at s
  rw [neg_one_pow_eq_pow_mod_two (D.count (pair v w) + D.count off),
    neg_one_pow_eq_pow_mod_two (D.count (single v) + D.count (single w))] at s
  have mod2 (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rw [Int.even_iff]
  unfold mixed constant
  rcases mod2 (D.count (pair v w) + D.count off) with hp | hp <;>
    rcases mod2 (D.count (single v) + D.count (single w)) with hs | hs <;>
    rw [hp, hs] at s <;> norm_num at s <;> omega

/-- Integer exponent notation that also handles negative coefficients. -/
noncomputable def phase (e : ℤ) : ℂ := Complex.I ^ e

theorem phase_add (a b : ℤ) : phase (a + b) = phase a * phase b :=
  zpow_add₀ Complex.I_ne_zero _ _

theorem phase_double (a : ℤ) : phase (2 * a) = (-1 : ℂ) ^ a := by
  unfold phase
  rw [zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by exact Complex.I_sq]

theorem phase_mod_four (e : ℤ) : phase e = phase (e % 4) := by
  have decomposition : e = e % 4 + 4 * (e / 4) := by omega
  conv_lhs => rw [decomposition]
  rw [phase_add]
  have fourth : phase (4 * (e / 4)) = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_assoc, phase_double, zpow_mul]
    norm_num
  rw [fourth, mul_one]

theorem phase_cases (e : ℤ) :
    phase e = 1 ∨ phase e = Complex.I ∨ phase e = -1 ∨ phase e = -Complex.I := by
  rw [phase_mod_four]
  have h : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left
    simp [h, phase]
  · right
    left
    simp [h, phase]
  · right
    right
    left
    rw [h, phase, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by exact Complex.I_sq]
  · right
    right
    right
    rw [h, show (3 : ℤ) = 2 * 1 + 1 by norm_num, phase_add, phase_double]
    simp [phase]

theorem phase_sum {A : Type*} (s : Finset A) (g : A → ℤ) :
    phase (∑ a ∈ s, g a) = ∏ a ∈ s, phase (g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [phase]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]

/-- Pointwise conversion to unary fourth-root phases and binary signs. -/
theorem matching_phase (x : V → Bool) :
    (Complex.I : ℂ) ^ D.count x =
      phase D.constant * (∏ v, phase (D.linear v * bit (x v))) *
        ∏ v, ∏ w, if v < w then
          (-1 : ℂ) ^ ((D.mixed v w / 2) * (bit (x v) * bit (x w))) else 1 := by
  rw [← zpow_natCast]
  change phase (D.count x : ℤ) = _
  rw [D.count_quadratic, phase_add, phase_add]
  simp_rw [phase_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro w _
  by_cases h : v < w
  · have he := D.mixed_even h.ne
    rw [Int.even_iff] at he
    have aux : D.mixed v w = 2 * (D.mixed v w / 2) := by omega
    rw [if_pos h, if_pos h, ← phase_double]
    congr 1
    conv_lhs => rw [aux]
    ring
  · simp [h, phase]

end ComponentChoices
section Boards

/-- The degree of a row or a column is the size of its support. -/
def Sparse (A : Fin n → Fin n → Prop) [DecidableRel A] : Prop :=
  (∀ r, (univ.filter (A r)).card ≤ 2) ∧
    (∀ c, (univ.filter (fun r => A r c)).card ≤ 2)

def Legal (A : Fin n → Fin n → Prop) (p : Perm (Fin n)) : Prop :=
  ∀ r, A r (p r)

instance legalDecidable (A : Fin n → Fin n → Prop) [DecidableRel A] (p : Perm (Fin n)) :
    Decidable (Legal A p) :=
  inferInstanceAs (Decidable (∀ r : Fin n, A r (p r)))

private theorem degreeUnique {T : Type*} [Fintype T] [DecidableEq T]
    {P : T → Prop} [DecidablePred P] (h : (univ.filter P).card ≤ 2)
    {a b c : T} (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by
  by_contra hbc
  have hs : ({a, b, c} : Finset T) ⊆ univ.filter P := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have hsize := Finset.card_le_card hs
  simp [hab, hac, hbc] at hsize
  omega

/-- Row normalization sends the reference matching to the identity. -/
def normalized (A : Fin n → Fin n → Prop) (base : Perm (Fin n)) :
    Fin n → Fin n → Prop := fun r s => A r (base s)

instance normalizedDecidable (A : Fin n → Fin n → Prop) [DecidableRel A]
    (base : Perm (Fin n)) : DecidableRel (normalized A base) :=
  fun r s => inferInstanceAs (Decidable (A r (base s)))

theorem sparse_normalized {A : Fin n → Fin n → Prop} [DecidableRel A] (h : Sparse A)
    (base : Perm (Fin n)) : Sparse (normalized A base) := by
  constructor
  · intro r
    have he : (univ.filter (normalized A base r)).map base.toEmbedding = univ.filter (A r) := by
      ext c
      simp only [mem_map, mem_filter, mem_univ, true_and, toEmbedding_apply, normalized]
      exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun hc => ⟨base.symm c, by simpa, base.apply_symm_apply c⟩⟩
    have hc := h.1 r
    rw [← he, card_map] at hc
    exact hc
  · intro c
    exact h.2 (base c)

section Normalized

variable (A : Fin n → Fin n → Prop) [DecidableRel A]

private def active (r : Fin n) : Prop := ∃ p : Perm (Fin n), Legal A p ∧ p r ≠ r

private noncomputable def switchAt (r : Fin n) : Fin n := by
  classical
  exact if h : active A r then h.choose r else r

omit [DecidableRel A] in
private theorem switchAt_ne_iff (r : Fin n) : switchAt A r ≠ r ↔ active A r := by
  classical
  unfold switchAt
  split
  · next h => exact ⟨fun _ => h, fun _ => h.choose_spec.2⟩
  · next h => simp [h]

omit [DecidableRel A] in
private theorem switchAt_legal (diag : ∀ r, A r r) (r : Fin n) : A r (switchAt A r) := by
  classical
  unfold switchAt
  split
  · next h => exact h.choose_spec.1 r
  · exact diag r

private theorem active_alternate (diag : ∀ r, A r r) (sparse : Sparse A)
    {r c : Fin n} (hc : A r c) (hne : c ≠ r) (hr : active A r) :
    c = switchAt A r :=
  degreeUnique (sparse.1 r) (diag r) hc (switchAt_legal A diag r) hne.symm
    ((switchAt_ne_iff A r).mpr hr).symm

/-- A normalized degree-two board has a single global switch containing exactly
the alternate edges that occur in some perfect matching. -/
noncomputable def normalizedSwitch (diag : ∀ r, A r r) (sparse : Sparse A) : Perm (Fin n) :=
  Equiv.ofBijective (switchAt A) <| Finite.injective_iff_bijective.mp (by
    intro r s hrs
    by_cases hr : active A r
    · by_cases hs : active A s
      · exact degreeUnique (sparse.2 (switchAt A r)) (diag _) (switchAt_legal A diag r)
          (hrs ▸ switchAt_legal A diag s)
          ((switchAt_ne_iff A r).mpr hr)
          (hrs.symm ▸ (switchAt_ne_iff A s).mpr hs)
      · have hsfix : switchAt A s = s := by simp [switchAt, hs]
        have hsabs (p : Perm (Fin n)) (hp : Legal A p) : p s = s := by
          by_contra hh
          exact hs ⟨p, hp, hh⟩
        obtain ⟨p, hp, hpr⟩ := hr
        have hpr' := active_alternate A diag sparse (hp r) hpr ⟨p, hp, hpr⟩
        exact p.injective (hpr'.trans (hrs.trans (hsfix.trans (hsabs p hp).symm)))
    · by_cases hs : active A s
      · have hrfix : switchAt A r = r := by simp [switchAt, hr]
        have hrabs (p : Perm (Fin n)) (hp : Legal A p) : p r = r := by
          by_contra hh
          exact hr ⟨p, hp, hh⟩
        obtain ⟨p, hp, hps⟩ := hs
        have hps' := active_alternate A diag sparse (hp s) hps ⟨p, hp, hps⟩
        exact p.injective ((hps'.trans (hrs.symm.trans (hrfix.trans (hrabs p hp).symm))).symm)
      · simpa [switchAt, hr, hs] using hrs)

theorem legal_iff_switch (diag : ∀ r, A r r) (sparse : Sparse A) (p : Perm (Fin n)) :
    Legal A p ↔ ∀ r, p r = r ∨ p r = normalizedSwitch A diag sparse r := by
  refine ⟨fun h r => ?_, fun h r => ?_⟩
  · by_cases hr : p r = r
    · exact Or.inl hr
    · exact Or.inr (active_alternate A diag sparse (h r) hr ⟨p, h, hr⟩)
  · rcases h r with hr | hr
    · rw [hr]
      exact diag r
    · rw [hr]
      exact switchAt_legal A diag r

end Normalized

section Cycles

variable (s : Perm (Fin n))

private def cycleRows (r : Fin n) : Finset (Fin n) := univ.filter (s.SameCycle r)

private theorem cycleRows_nonempty (r : Fin n) : (cycleRows s r).Nonempty := by
  refine ⟨r, mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩⟩

/-- Choose the least row in each cycle as its canonical component index. -/
def representative (r : Fin n) : Fin n := (cycleRows s r).min' (cycleRows_nonempty s r)

theorem sameCycle_representative (r : Fin n) : s.SameCycle r (representative s r) :=
  (mem_filter.mp (Finset.min'_mem _ _)).2

theorem representative_eq_of_sameCycle {r t : Fin n} (h : s.SameCycle r t) :
    representative s r = representative s t := by
  have he : cycleRows s r = cycleRows s t := by
    ext u
    simp only [cycleRows, mem_filter, mem_univ, true_and]
    exact ⟨h.symm.trans, h.trans⟩
  unfold representative
  congr

theorem representative_idem (r : Fin n) : representative s (representative s r) = representative s r :=
  representative_eq_of_sameCycle s (sameCycle_representative s r).symm

abbrev Toggle := {r : Fin n // representative s r = r ∧ s r ≠ r}

private theorem moved_consistent (p : Perm (Fin n)) (h : ∀ r, p r = r ∨ p r = s r)
    (r : Fin n) : p (s r) ≠ s r ↔ p r ≠ r := by
  constructor
  · intro hsr hpr
    obtain ⟨t, ht⟩ := p.surjective (s r)
    rcases h t with hfix | hmove
    · have hts : t = s r := hfix.symm.trans ht
      exact hsr (hts ▸ ht)
    · have htr : t = r := s.injective (hmove.symm.trans ht)
      have hsr' : s r = r := (htr ▸ ht : p r = s r).symm.trans hpr
      exact hsr ((congrArg p hsr').trans (hpr.trans hsr'.symm))
  · intro hpr hsr
    have eq := p.injective ((h r).resolve_left hpr |>.trans hsr.symm)
    exact hpr (((h r).resolve_left hpr).trans eq.symm)

private theorem moved_cycle (p : Perm (Fin n)) (h : ∀ r, p r = r ∨ p r = s r)
    {r t : Fin n} (ht : s.SameCycle r t) : p t ≠ t ↔ p r ≠ r := by
  obtain ⟨k, rfl⟩ := ht.exists_nat_pow_eq
  clear ht
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, moved_consistent s p h, ih]

/-- Extend the actual cycle bits by zero at all unused row indices. -/
def extendBits (x : Toggle s → Bool) (r : Fin n) : Bool :=
  if h : representative s r = r ∧ s r ≠ r then x ⟨r,h⟩ else false

def cycleChoices (base : Perm (Fin n)) : ComponentChoices n (Fin n) where
  base := base
  owner := representative s
  switch := s
  switch_owner r := representative_eq_of_sameCycle s ((Perm.SameCycle.refl s r).apply_left)

def cycleMatching :
    (Toggle s → Bool) ≃ {p : Perm (Fin n) // ∀ r, p r = r ∨ p r = s r} where
  toFun x := ⟨(cycleChoices s 1).flip (extendBits s x), fun r => by
    change (if extendBits s x (representative s r) then s r else r) = r ∨
      (if extendBits s x (representative s r) then s r else r) = s r
    split <;> simp⟩
  invFun p v := decide (p.1 v ≠ v)
  left_inv x := by
    funext v
    change decide ((if extendBits s x (representative s v) then s v else v) ≠ v) = x v
    rw [v.2.1]
    cases hv : x v <;> simp [extendBits, v.2, hv]
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro r
    change (if extendBits s (fun v => decide (p.1 v ≠ v)) (representative s r) then s r else r) = p.1 r
    by_cases h : s r = r
    · rcases p.2 r with e | e
      · simp [h, e]
      · simp [h, e]
    · have hrepr : s (representative s r) ≠ representative s r :=
        fun e => h ((sameCycle_representative s r).apply_eq_self_iff.mpr e)
      have hm := moved_cycle s p.1 p.2 (sameCycle_representative s r)
      rw [extendBits, dif_pos ⟨representative_idem s r, hrepr⟩]
      change (if decide (p.1 (representative s r) ≠ representative s r) then s r else r) = p.1 r
      by_cases hp : p.1 r = r
      · simp [hm, hp]
      · simp [hm, h, (p.2 r).resolve_left hp]

end Cycles

/-- The alternate edges that occur in some legal matching, expressed in the
reference matching's column coordinates. -/
noncomputable def boardSwitch {A : Fin n → Fin n → Prop} [DecidableRel A]
    {base : Perm (Fin n)} (hb : Legal A base) (h : Sparse A) : Perm (Fin n) :=
  normalizedSwitch (normalized A base) hb (sparse_normalized h base)

/-- The actual eligible cycle choices are in bijection with the board's legal permutations. -/
noncomputable def boardMatching {A : Fin n → Fin n → Prop} [DecidableRel A]
    {base : Perm (Fin n)} (hb : Legal A base) (h : Sparse A) :
    (Toggle (boardSwitch hb h) → Bool) ≃ {p : Perm (Fin n) // Legal A p} := by
  let s := boardSwitch hb h
  refine (cycleMatching s).trans ?_
  have aux (p : Perm (Fin n)) : Legal A (base * p) ↔ ∀ r, p r = r ∨ p r = s r :=
    legal_iff_switch (normalized A base) hb (sparse_normalized h base) p
  exact
    { toFun := fun p => ⟨base * p.1, (aux p.1).mpr p.2⟩
      invFun := fun p => ⟨base⁻¹ * p.1, (aux _).mp (by simpa using p.2)⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun p => Subtype.ext (by simp) }

theorem boardMatching_eq {A : Fin n → Fin n → Prop} [DecidableRel A]
    {base : Perm (Fin n)} (hb : Legal A base) (h : Sparse A)
    (x : Toggle (boardSwitch hb h) → Bool) :
    ((boardMatching hb h x).val) =
      (cycleChoices (boardSwitch hb h) base).matching (extendBits _ x) :=
  rfl

noncomputable def qPermanent (A : Fin n → Fin n → Prop) [DecidableRel A] (q : ℂ) : ℂ :=
  ∑ p : Perm (Fin n), if Legal A p then q^(MarkedSign.invs p).card else 0

theorem qPermanent_eq_zero {A : Fin n → Fin n → Prop} [DecidableRel A]
    (h : ¬ ∃ p : Perm (Fin n), Legal A p) (q : ℂ) :
    qPermanent A q = 0 := by
  simp [qPermanent, not_exists.mp h]

theorem qPermanent_eq_component_sum {A : Fin n → Fin n → Prop} [DecidableRel A]
    {base : Perm (Fin n)} (hb : Legal A base) (h : Sparse A) (q : ℂ) :
    qPermanent A q = ∑ x : Toggle (boardSwitch hb h) → Bool,
      q ^ ((cycleChoices (boardSwitch hb h) base).count (extendBits _ x)) := by
  unfold qPermanent
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Legal A) _ (fun p => by simp)]
  exact ((boardMatching hb h).sum_comp
    (fun p => q ^ (MarkedSign.invs (p : Perm (Fin n))).card)).symm

/-- The fourth-root permanent of a sparse support board is a Boolean quadratic
phase sum, with one free bit per nontrivial alternating cycle. -/
theorem qPermanent_I_eq_phase_sum {A : Fin n → Fin n → Prop} [DecidableRel A]
    {base : Perm (Fin n)} (hb : Legal A base) (h : Sparse A) :
    let s := boardSwitch hb h
    let D := cycleChoices s base
    qPermanent A Complex.I = ∑ x : Toggle s → Bool,
      ComponentChoices.phase D.constant *
        (∏ v, ComponentChoices.phase (D.linear v * ComponentChoices.bit (extendBits s x v))) *
        ∏ v, ∏ w, if v < w then
          (-1 : ℂ) ^ ((D.mixed v w / 2) *
            (ComponentChoices.bit (extendBits s x v) * ComponentChoices.bit (extendBits s x w)))
        else 1 := by
  dsimp only
  rw [qPermanent_eq_component_sum hb h]
  exact Finset.sum_congr rfl fun x _ => ComponentChoices.matching_phase _ _

end Boards

namespace Elimination

open ComponentChoices (phase bit phase_add phase_mod_four)

theorem phase_congr {a b : ℤ} (h : a ≡ b [ZMOD 4]) : phase a = phase b := by
  rw [phase_mod_four a, phase_mod_four b, h.eq]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_two : phase 2 = -1 := by
  simpa using ComponentChoices.phase_double 1

private theorem phase_four : phase 4 = 1 :=
  (phase_congr (show (4 : ℤ) ≡ 0 [ZMOD 4] by decide)).trans phase_zero

theorem phase_table (a : ℤ) :
    phase a = if a % 4 = 0 then 1 else if a % 4 = 1 then Complex.I
      else if a % 4 = 2 then -1 else -Complex.I := by
  rw [phase_mod_four a]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simp [h, phase]
  · simp [h, phase]
  · norm_num [h, phase_two]
  · rw [h, show (3 : ℤ) = 2 * 1 + 1 by norm_num, phase_add, ComponentChoices.phase_double]
    norm_num [phase]

theorem square_mod_four (l : ℤ) : l ^ 2 ≡ l % 2 [ZMOD 4] := by
  apply ((Int.mod_modEq l 4).symm.pow 2).trans
  have hb : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  rcases hb with hb | hb | hb | hb <;> rw [hb] <;> change _ % 4 = (l % 2) % 4 <;>
    norm_num <;> omega

private theorem twice_parity (l : ℤ) : (2 * l) ≡ (2 * (l % 2)) [ZMOD 4] := by
  change (2 * l) % 4 = (2 * (l % 2)) % 4
  omega

/-- An odd unary pivot removes one variable. The square is a quadratic lift of
the linear parity seen by the pivot. -/
theorem odd_pivot (a l : ℤ) (ha : a % 2 = 1) :
    (∑ x : Bool, phase ((a + 2 * l) * bit x)) =
      (1 + phase a) * phase (-a * l ^ 2) := by
  rw [Fintype.sum_bool]
  simp only [bit, Bool.false_eq_true, if_false, if_true, mul_zero, mul_one]
  have hleft := phase_congr ((Int.ModEq.refl a).add (twice_parity l))
  have hright := phase_congr ((Int.ModEq.refl (-a)).mul (square_mod_four l))
  rw [hleft, hright]
  by_cases hl : l % 2 = 0
  · simp [hl, phase]
    ring
  · have hl : l % 2 = 1 := by omega
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases ha4 with h | h
    · have hp : (a + 2) % 4 = 3 := by omega
      have hn : (-a) % 4 = 3 := by omega
      simp [hl, phase_table, h, hp, hn]
      rw [add_mul, one_mul, Complex.I_mul_I]
      ring
    · have hp : (a + 2) % 4 = 1 := by omega
      have hn : (-a) % 4 = 1 := by omega
      simp [hl, phase_table, h, hp, hn]
      rw [add_mul, one_mul, neg_mul, Complex.I_mul_I]
      ring

/-- An even pivot with a nonzero coupling removes two variables. The first summation
imposes the parity condition that determines the second bit. -/
theorem pair_pivot (a b l m : ℤ) (ha : a % 2 = 0) :
    (∑ x : Bool, ∑ y : Bool,
      phase ((a + 2 * l) * bit x + (b + 2 * m) * bit y + 2 * bit x * bit y)) =
    2 * phase (b * (a / 2 + l) ^ 2 + 2 * (a / 2 + l) * m) := by
  let p := a / 2 + l
  have hpa : a + 2 * l = 2 * p := by dsimp [p]; omega
  change _ = 2 * phase (b * p ^ 2 + 2 * p * m)
  simp only [hpa, Fintype.sum_bool, bit, Bool.false_eq_true, if_false, if_true,
    mul_zero, mul_one, add_zero, zero_add]
  have htwo : phase (2 * p) = phase (2 * (p % 2)) := phase_congr (twice_parity p)
  have htwop : phase (2 * p + 2) = phase (2 * (p % 2) + 2) :=
    phase_congr ((twice_parity p).add (Int.ModEq.refl 2))
  have hquadratic : phase (b * p ^ 2 + 2 * p * m) = phase (b * (p % 2) + 2 * (p % 2) * m) :=
    phase_congr (((Int.ModEq.refl b).mul (square_mod_four p)).add
      ((twice_parity p).mul (Int.ModEq.refl m)))
  rw [hquadratic, show 2 * p + (b + 2 * m) + 2 = (2 * p + 2) + (b + 2 * m) by ring,
    phase_add (2 * p + 2), htwo, htwop]
  have h : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h with h | h
  · norm_num [h, phase_zero, phase_two]
    ring
  · norm_num [h, phase_zero, phase_two, phase_four]
    ring

/-- An isolated even pivot contributes a scalar or makes the sum vanish. -/
theorem isolated_pivot (a : ℤ) :
    (∑ x : Bool, phase (a * bit x)) = 1 + phase a := by
  rw [Fintype.sum_bool]
  simp [bit, phase, add_comm]

end Elimination

end QLineGauss
