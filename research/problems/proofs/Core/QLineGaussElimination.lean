import Core.QLineGauss
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Coefficient-based elimination for Boolean quadratic phases modulo four. -/

namespace QLineGauss.Elimination

open Finset BigOperators ComponentChoices

/-- Integer coefficients with an implicit factor of two on the mixed part.
Either orientation and the diagonal are allowed in the mixed coefficient matrix. -/
structure Quadratic (n : ℕ) where
  constant : ℤ
  unary : Fin n → ℤ
  mixed : Fin n → Fin n → ℤ

namespace Quadratic

variable {n : ℕ}

def linear (a : Fin n → ℤ) (x : Fin n → Bool) : ℤ :=
  ∑ i, a i * bit (x i)

def affine (c : ℤ) (a : Fin n → ℤ) (x : Fin n → Bool) : ℤ :=
  c + linear a x

def eval (Q : Quadratic n) (x : Fin n → Bool) : ℤ :=
  affine Q.constant Q.unary x + 2 * ∑ i, ∑ j, Q.mixed i j * bit (x i) * bit (x j)

noncomputable def sumPhase (Q : Quadratic n) : ℂ :=
  ∑ x : Fin n → Bool, phase (Q.eval x)

def tail (Q : Quadratic (n + 1)) : Quadratic n where
  constant := Q.constant
  unary i := Q.unary i.succ
  mixed i j := Q.mixed i.succ j.succ

def pivot (Q : Quadratic (n + 1)) : ℤ :=
  Q.unary 0 + 2 * Q.mixed 0 0

def incident (Q : Quadratic (n + 1)) (j : Fin n) : ℤ :=
  Q.mixed 0 j.succ + Q.mixed j.succ 0

def reindex (Q : Quadratic n) (e : Equiv.Perm (Fin n)) : Quadratic n where
  constant := Q.constant
  unary i := Q.unary (e i)
  mixed i j := Q.mixed (e i) (e j)

private theorem bit_sq (b : Bool) : bit b ^ 2 = bit b := by
  cases b <;> norm_num [bit]

private theorem bit_self_mul (b : Bool) : bit b * bit b = bit b := by
  rw [← sq, bit_sq]

theorem eval_cons (Q : Quadratic (n + 1)) (x : Bool) (y : Fin n → Bool) :
    Q.eval (Fin.cons x y) =
      Q.tail.eval y + (Q.pivot + 2 * linear Q.incident y) * bit x := by
  unfold eval affine linear tail pivot incident
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  have diag : Q.mixed 0 0 * bit x * bit x = Q.mixed 0 0 * bit x := by
    rw [mul_assoc, bit_self_mul]
  have left : (∑ i : Fin n, Q.mixed i.succ 0 * bit (y i) * bit x) =
      bit x * ∑ i, Q.mixed i.succ 0 * bit (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have right : (∑ i : Fin n, Q.mixed 0 i.succ * bit x * bit (y i)) =
      bit x * ∑ i, Q.mixed 0 i.succ * bit (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [diag, left, right]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

theorem eval_reindex (Q : Quadratic n) (e : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (Q.reindex e).eval x = Q.eval (x ∘ e.symm) := by
  unfold eval affine linear reindex
  have h1 := Equiv.sum_comp e (fun i => Q.unary i * bit (x (e.symm i)))
  have h2 := Equiv.sum_comp e (fun i => ∑ j, Q.mixed i j * bit (x (e.symm i)) * bit (x (e.symm j)))
  have h3 (i : Fin n) :=
    Equiv.sum_comp e (fun j => Q.mixed (e i) j * bit (x i) * bit (x (e.symm j)))
  simp only [Equiv.symm_apply_apply] at h1 h2 h3
  simp only [Function.comp_apply, ← h1, ← h2]
  simp_rw [← h3]

theorem sumPhase_reindex (Q : Quadratic n) (e : Equiv.Perm (Fin n)) :
    (Q.reindex e).sumPhase = Q.sumPhase := by
  unfold sumPhase
  let p : Equiv.Perm (Fin n → Bool) := (Equiv.arrowCongr e (Equiv.refl Bool))
  exact (Fintype.sum_equiv p _ _ fun x => Q.eval_reindex e x ▸ rfl)

private theorem sum_cons (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ x, f x) = ∑ y : Fin n → Bool, ∑ x : Bool, f (Fin.cons x y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

/-- Add one scalar times the square of an affine form. The diagonal folds into the
unary coefficients because all coordinates are Boolean. -/
def addSquare (Q : Quadratic n) (scale c : ℤ) (a : Fin n → ℤ) : Quadratic n where
  constant := Q.constant + scale * c ^ 2
  unary i := Q.unary i + scale * (2 * c * a i + a i ^ 2)
  mixed i j := Q.mixed i j + if i < j then scale * (a i * a j) else 0

private theorem linear_sq {n : ℕ} (a : Fin n → ℤ) (x : Fin n → Bool) :
    (linear a x) ^ 2 =
      (∑ i, a i ^ 2 * bit (x i)) +
      2 * ∑ i, ∑ j, if i < j then a i * a j * bit (x i) * bit (x j) else 0 := by
  induction n with
  | zero => simp [linear]
  | succ n ih =>
    unfold linear
    simp only [Fin.sum_univ_succ]
    have aux (i j : Fin n) : (i.succ : Fin (n + 1)) < j.succ ↔ i < j :=
      Fin.succ_lt_succ_iff
    have hz (i : Fin n) : (0 : Fin (n + 1)) < i.succ := Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i)
    simp only [Fin.lt_irrefl, hz, Fin.not_lt_zero, if_false, if_true, zero_add,
      aux]
    have ih' := ih (fun i => a i.succ) (fun i => x i.succ)
    unfold linear at ih'
    have hsum : (∑ i : Fin n, a 0 * a i.succ * bit (x 0) * bit (x i.succ)) =
        a 0 * bit (x 0) * ∑ i : Fin n, a i.succ * bit (x i.succ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    calc
      _ = (a 0 * bit (x 0)) ^ 2 +
          2 * (a 0 * bit (x 0)) * (∑ i : Fin n, a i.succ * bit (x i.succ)) +
          (∑ i : Fin n, a i.succ * bit (x i.succ)) ^ 2 := by ring
      _ = _ := by
        rw [ih', mul_pow, bit_sq]
        ring_nf

theorem eval_addSquare (Q : Quadratic n) (scale c : ℤ) (a : Fin n → ℤ) (x : Fin n → Bool) :
    (Q.addSquare scale c a).eval x = Q.eval x + scale * (affine c a x) ^ 2 := by
  have h1 :
      (∑ i : Fin n, (Q.unary i + scale * (2 * c * a i + a i ^ 2)) * bit (x i)) =
        linear Q.unary x +
          scale * (2 * c * linear a x + ∑ i, a i ^ 2 * bit (x i)) := by
    unfold linear
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n,
        (Q.mixed i j + (if i < j then scale * (a i * a j) else 0)) * bit (x i) * bit (x j)) =
        (∑ i, ∑ j, Q.mixed i j * bit (x i) * bit (x j)) +
          scale * ∑ i, ∑ j, if i < j then a i * a j * bit (x i) * bit (x j) else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  unfold eval addSquare affine
  rw [show linear (fun i => Q.unary i + scale * (2 * c * a i + a i ^ 2)) x = _ from h1, h2]
  calc
    _ = Q.constant + linear Q.unary x + 2 * (∑ i, ∑ j, Q.mixed i j * bit (x i) * bit (x j)) +
        scale * (c ^ 2 + 2 * c * linear a x +
          ((∑ i, a i ^ 2 * bit (x i)) +
            2 * ∑ i, ∑ j, if i < j then a i * a j * bit (x i) * bit (x j) else 0)) := by ring
    _ = _ := by rw [← linear_sq]; ring

/-- Add twice the product of two affine forms. -/
def addTwiceProduct (Q : Quadratic n) (c d : ℤ) (a b : Fin n → ℤ) : Quadratic n where
  constant := Q.constant + 2 * c * d
  unary i := Q.unary i + 2 * (c * b i + d * a i)
  mixed i j := Q.mixed i j + a i * b j

theorem eval_addTwiceProduct (Q : Quadratic n) (c d : ℤ) (a b : Fin n → ℤ) (x : Fin n → Bool) :
    (Q.addTwiceProduct c d a b).eval x =
      Q.eval x + 2 * affine c a x * affine d b x := by
  have h1 :
      (∑ i : Fin n, (Q.unary i + 2 * (c * b i + d * a i)) * bit (x i)) =
        linear Q.unary x + 2 * (c * linear b x + d * linear a x) := by
    unfold linear
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n,
        (Q.mixed i j + a i * b j) * bit (x i) * bit (x j)) =
        (∑ i, ∑ j, Q.mixed i j * bit (x i) * bit (x j)) + linear a x * linear b x := by
    unfold linear
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold eval addTwiceProduct affine
  rw [show linear (fun i => Q.unary i + 2 * (c * b i + d * a i)) x = _ from h1, h2]
  ring

private theorem sum_cons₂ (f : (Fin (n + 2) → Bool) → ℂ) :
    (∑ v, f v) = ∑ z : Fin n → Bool, ∑ x : Bool, ∑ y : Bool,
      f (Fin.cons x (Fin.cons y z)) := by
  rw [sum_cons f, sum_cons (fun v : Fin (n + 1) → Bool => ∑ x : Bool, f (Fin.cons x v))]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_comm

private def oddStep (Q : Quadratic (n + 1)) : Quadratic n :=
  Q.tail.addSquare (-Q.pivot) 0 Q.incident

theorem sumPhase_odd (Q : Quadratic (n + 1)) (ha : Q.pivot % 2 = 1) :
    Q.sumPhase = (1 + phase Q.pivot) * Q.oddStep.sumPhase := by
  unfold sumPhase
  rw [sum_cons, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [eval_cons, phase_add (Q.tail.eval y), ← Finset.mul_sum, odd_pivot _ _ ha]
  unfold oddStep
  rw [eval_addSquare, affine, zero_add, phase_add]
  ring

theorem sumPhase_isolated (Q : Quadratic (n + 1)) (h : ∀ j, Q.incident j % 2 = 0) :
    Q.sumPhase = (1 + phase Q.pivot) * Q.tail.sumPhase := by
  unfold sumPhase
  rw [sum_cons, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [eval_cons, phase_add (Q.tail.eval y), ← Finset.mul_sum]
  have he : linear Q.incident y = 2 * linear (fun i => Q.incident i / 2) y := by
    unfold linear
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, show Q.incident i = 2 * (Q.incident i / 2) by have := h i; omega]
  have hp (x : Bool) : phase ((Q.pivot + 2 * linear Q.incident y) * bit x) =
      phase (Q.pivot * bit x) := by
    cases x
    · simp [bit]
    · apply phase_congr
      simp only [bit, if_true, mul_one, he]
      change (Q.pivot + 2 * (2 * linear (fun i => Q.incident i / 2) y)) % 4 = Q.pivot % 4
      omega
  simp_rw [hp, isolated_pivot]
  exact mul_comm _ _

private theorem eval_cons₂ (Q : Quadratic (n + 2)) (x y : Bool) (z : Fin n → Bool) :
    Q.eval (Fin.cons x (Fin.cons y z)) =
      Q.tail.tail.eval z +
        ((Q.pivot + 2 * linear (fun i => Q.incident i.succ) z) * bit x +
          (Q.tail.pivot + 2 * linear Q.tail.incident z) * bit y +
          2 * Q.incident 0 * bit x * bit y) := by
  rw [eval_cons, eval_cons]
  unfold linear
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private def pairStep (Q : Quadratic (n + 2)) : Quadratic n :=
  let a := fun i => Q.incident i.succ
  let b := Q.tail.incident
  let c := Q.pivot / 2
  (Q.tail.tail.addSquare Q.tail.pivot c a).addTwiceProduct c 0 a b

theorem sumPhase_pair (Q : Quadratic (n + 2)) (ha : Q.pivot % 2 = 0)
    (hk : Q.incident 0 % 2 = 1) : Q.sumPhase = 2 * Q.pairStep.sumPhase := by
  unfold sumPhase
  rw [sum_cons₂, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hp (x y : Bool) : phase (Q.eval (Fin.cons x (Fin.cons y z))) =
      phase (Q.tail.tail.eval z) *
        phase ((Q.pivot + 2 * linear (fun i => Q.incident i.succ) z) * bit x +
          (Q.tail.pivot + 2 * linear Q.tail.incident z) * bit y + 2 * bit x * bit y) := by
    rw [eval_cons₂, phase_add]
    congr 1
    apply phase_congr
    apply (Int.ModEq.refl _).add
    apply (Int.ModEq.mul (b := 2 * bit x) (d := bit y)) ?_ (Int.ModEq.refl _)
    apply (Int.ModEq.mul (b := 2) (d := bit x)) ?_ (Int.ModEq.refl _)
    change (2 * Q.incident 0) % 4 = 2 % 4
    omega
  simp_rw [hp, ← Finset.mul_sum, pair_pivot _ _ _ _ ha]
  unfold pairStep
  rw [eval_addTwiceProduct, eval_addSquare]
  simp only [affine, zero_add]
  rw [add_assoc, phase_add (Q.tail.tail.eval z)]
  ring

/-- Materialize the active coefficients and reduce them to their operative residues. -/
def materialize (Q : Quadratic n) : Quadratic n :=
  let a := Array.ofFn (fun i => Q.unary i % 4)
  let b := Array.ofFn (fun i => Array.ofFn (fun j => Q.mixed i j % 2))
  { constant := Q.constant % 4
    unary := fun i => a[i.val]'(by simp [a])
    mixed := fun i j => (b[i.val]'(by simp [b]))[j.val]'(by simp [b]) }

private theorem sum_modEq {T : Type*} {m : ℤ} (s : Finset T) (f g : T → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem sumPhase_materialize (Q : Quadratic n) : Q.materialize.sumPhase = Q.sumPhase := by
  unfold sumPhase
  apply Finset.sum_congr rfl
  intro x _
  apply phase_congr
  unfold eval affine linear
  simp only [materialize, Array.getElem_ofFn]
  apply Int.ModEq.add
  · apply (Int.mod_modEq _ _).add
    exact sum_modEq _ _ _ (fun i _ => (Int.mod_modEq _ _).mul (Int.ModEq.refl _))
  · refine Int.ModEq.mul_left' (c := 2) (n := 2) ?_
    refine sum_modEq _ _ _ (fun i _ => sum_modEq _ _ _ (fun j _ => ?_))
    exact ((Int.mod_modEq _ _).mul (Int.ModEq.refl _)).mul (Int.ModEq.refl _)

private def search (Q : Quadratic (n + 1)) : Option (Fin n) :=
  (List.finRange n).find? (fun j => decide (Q.incident j % 2 = 1))

private theorem search_none (Q : Quadratic (n + 1)) (h : Q.search = none) :
    ∀ j, Q.incident j % 2 = 0 := by
  intro j
  have h' := (List.find?_eq_none.mp h) j (List.mem_finRange j)
  simp only [decide_eq_true_eq] at h'
  omega

private theorem search_some (Q : Quadratic (n + 1)) {j : Fin n} (h : Q.search = some j) :
    Q.incident j % 2 = 1 := by
  apply of_decide_eq_true
  exact List.find?_some (p := fun j => decide (Q.incident j % 2 = 1)) h

private def putPartnerFirst (Q : Quadratic (n + 2)) (j : Fin (n + 1)) : Quadratic (n + 2) :=
  Q.reindex (Equiv.swap ((0 : Fin (n + 1)).succ) j.succ)

private theorem swap_zero (j : Fin (n + 1)) :
    Equiv.swap ((0 : Fin (n + 1)).succ) j.succ 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm

private theorem partner_pivot (Q : Quadratic (n + 2)) (j : Fin (n + 1)) :
    (Q.putPartnerFirst j).pivot = Q.pivot := by
  simp only [putPartnerFirst, pivot, reindex, swap_zero]

private theorem partner_incident (Q : Quadratic (n + 2)) (j : Fin (n + 1)) :
    (Q.putPartnerFirst j).incident 0 = Q.incident j := by
  simp only [putPartnerFirst, incident, reindex, swap_zero, Equiv.swap_apply_left]

private theorem partner_sum (Q : Quadratic (n + 2)) (j : Fin (n + 1)) :
    (Q.putPartnerFirst j).sumPhase = Q.sumPhase :=
  Q.sumPhase_reindex _

/-- Exact fourth roots as Gaussian integers, with all output arithmetic executable. -/
def gaussianPhase (a : ℤ) : GaussianInt :=
  if a % 4 = 0 then 1 else if a % 4 = 1 then ⟨0, 1⟩
    else if a % 4 = 2 then -1 else ⟨0, -1⟩

theorem gaussianPhase_correct (a : ℤ) : GaussianInt.toComplex (gaussianPhase a) = phase a := by
  rw [phase_table]
  unfold gaussianPhase
  split
  · exact map_one _
  split
  · simp [GaussianInt.toComplex_def']
  split
  · simp
  · simp [GaussianInt.toComplex_def']

/-- Eliminate an odd or isolated pivot, or use an even pivot with one coupled
partner. The active matrix is rebuilt over bounded residues at each stage. -/
def gauss : (n : ℕ) → Quadratic n → GaussianInt
  | 0, Q => gaussianPhase Q.constant
  | 1, Q => (1 + gaussianPhase Q.pivot) * gaussianPhase Q.constant
  | n + 2, Q =>
    let P := Q.materialize
    if P.pivot % 2 = 1 then
      (1 + gaussianPhase P.pivot) * gauss (n + 1) P.oddStep
    else
      match P.search with
      | none =>
        if P.pivot % 4 = 2 then 0
        else 2 * gauss (n + 1) P.tail
      | some j => 2 * gauss n (P.putPartnerFirst j).pairStep
termination_by structural n _ => n

private theorem sumPhase_zero (Q : Quadratic 0) : Q.sumPhase = phase Q.constant := by
  unfold sumPhase
  have : Unique (Fin 0 → Bool) := Pi.uniqueOfIsEmpty _
  simp [eval, affine, linear]

private theorem gaussian_two : GaussianInt.toComplex 2 = 2 := by
  rw [show (2 : GaussianInt) = 1 + 1 by decide, map_add, map_one]
  norm_num

theorem gauss_correct (n : ℕ) (Q : Quadratic n) :
    GaussianInt.toComplex (gauss n Q) = Q.sumPhase := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [gauss, gaussianPhase_correct, sumPhase_zero]
    | 1 =>
      rw [sumPhase_isolated Q (fun i => Fin.elim0 i), sumPhase_zero]
      simp [gauss, gaussianPhase_correct, Quadratic.tail]
    | n + 2 =>
      rw [gauss]
      let P := Q.materialize
      rw [← sumPhase_materialize Q]
      change GaussianInt.toComplex
        (if P.pivot % 2 = 1 then
          (1 + gaussianPhase P.pivot) * gauss (n + 1) P.oddStep
        else
          match P.search with
          | none => if P.pivot % 4 = 2 then 0 else 2 * gauss (n + 1) P.tail
          | some j => 2 * gauss n (P.putPartnerFirst j).pairStep) = P.sumPhase
      by_cases ha : P.pivot % 2 = 1
      · simp only [ha, if_true, map_mul, map_add, map_one, gaussianPhase_correct,
          ih (n + 1) (by omega)]
        exact (sumPhase_odd P ha).symm
      · rw [if_neg ha]
        have heven : P.pivot % 2 = 0 := by omega
        cases hs : P.search with
        | none =>
          rw [sumPhase_isolated P (search_none P hs)]
          by_cases hz : P.pivot % 4 = 2
          · simp [hz, phase_table]
          · have hh : P.pivot % 4 = 0 := by omega
            norm_num [hh, phase_table, ih (n + 1) (by omega), gaussian_two]
        | some j =>
          have hp : (P.putPartnerFirst j).pivot % 2 = 0 := by simpa [partner_pivot] using heven
          have hk : (P.putPartnerFirst j).incident 0 % 2 = 1 := by
            simpa [partner_incident] using search_some P hs
          rw [← partner_sum P j, sumPhase_pair (P.putPartnerFirst j) hp hk]
          norm_num [ih n (by omega), gaussian_two]

section Board

variable {A : Fin n → Fin n → Prop} [DecidableRel A]
variable {base : Equiv.Perm (Fin n)} (hb : Legal A base) (h : Sparse A)

/-- Write the actual nontrivial component bits in a dense coefficient array. -/
noncomputable def ofBoard :
    Quadratic (Fintype.card (Toggle (boardSwitch hb h))) :=
  let s := boardSwitch hb h
  let e := (Fintype.equivFin (Toggle s)).symm
  let D := cycleChoices s base
  { constant := D.constant
    unary i := D.linear (e i)
    mixed i j := if (e i).val < (e j).val then D.mixed (e i) (e j) / 2 else 0 }

private theorem sum_extend (s : Equiv.Perm (Fin n)) (x : Toggle s → Bool)
    (f : Fin n → Bool → ℤ) (hf : ∀ i, f i false = 0) :
    (∑ i, f i (extendBits s x i)) = ∑ i : Toggle s, f i (x i) := by
  let p (i : Fin n) := representative s i = i ∧ s i ≠ i
  calc
    _ = ∑ i with p i, f i (extendBits s x i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i
      · rw [if_pos hi]
      · rw [if_neg hi, extendBits, dif_neg hi, hf]
    _ = _ := by
      rw [Finset.sum_subtype (p := p) _ (fun i => by simp)]
      exact Finset.sum_congr rfl fun i _ => by rw [extendBits, dif_pos i.2]

theorem eval_ofBoard
    (x : Fin (Fintype.card (Toggle (boardSwitch hb h))) → Bool) :
    let s := boardSwitch hb h
    let e := Fintype.equivFin (Toggle s)
    ((cycleChoices s base).count (extendBits s (x ∘ e)) : ℤ) =
      (ofBoard hb h).eval x := by
  dsimp only
  let s := boardSwitch hb h
  let e := Fintype.equivFin (Toggle s)
  let D := cycleChoices s base
  let y := x ∘ e
  change (D.count (extendBits s y) : ℤ) = (ofBoard hb h).eval x
  rw [D.count_quadratic]
  have unary :
      (∑ i, D.linear i * bit (extendBits s y i)) = ∑ j, D.linear (e.symm j) * bit (x j) := by
    rw [sum_extend s y (fun i b => D.linear i * bit b) (fun i => by simp [bit])]
    rw [← e.symm.sum_comp (fun i => D.linear i * bit (y i))]
    simp [y]
  let f (i j : Fin n) (u v : Bool) : ℤ :=
    if i < j then D.mixed i j * (bit u * bit v) else 0
  have zeroL (i j : Fin n) (v : Bool) : f i j false v = 0 := by simp [f, bit]
  have zeroR (i j : Fin n) (u : Bool) : f i j u false = 0 := by simp [f, bit]
  have binary :
      (∑ i, ∑ j, f i j (extendBits s y i) (extendBits s y j)) =
      ∑ i : Toggle s, ∑ j : Toggle s, f i j (y i) (y j) := by
    rw [sum_extend s y (fun i u => ∑ j, f i j u (extendBits s y j))
      (fun i => by simp only [zeroL, Finset.sum_const_zero])]
    exact Finset.sum_congr rfl fun i _ => sum_extend s y _ (fun j => zeroR i j (y i))
  rw [unary]
  change D.constant + _ + (∑ i, ∑ j, f i j (extendBits s y i) (extendBits s y j)) = _
  rw [binary]
  have reindex :
      (∑ i : Toggle s, ∑ j : Toggle s, f i j (y i) (y j)) =
        ∑ i, ∑ j, f (e.symm i) (e.symm j) (x i) (x j) := by
    rw [← e.symm.sum_comp (fun i => ∑ j : Toggle s, f i j (y i) (y j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.symm.sum_comp (fun j => f (e.symm i) j (y (e.symm i)) (y j))]
    simp [y]
  rw [reindex]
  unfold ofBoard eval affine linear
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change f (e.symm i) (e.symm j) (x i) (x j) =
    2 * ((if (e.symm i).val < (e.symm j).val then D.mixed (e.symm i) (e.symm j) / 2 else 0) *
      bit (x i) * bit (x j))
  by_cases hlt : (e.symm i).val < (e.symm j).val
  · have he := D.mixed_even hlt.ne
    rw [Int.even_iff] at he
    have hhalf : 2 * (D.mixed (e.symm i) (e.symm j) / 2) = D.mixed (e.symm i) (e.symm j) := by omega
    dsimp only [f]
    rw [if_pos hlt, if_pos hlt]
    conv_lhs => rw [← hhalf]
    ring
  · simp [f, hlt]

/-- The verified coefficient evaluator returns the fourth-root permanent exactly. -/
theorem gauss_ofBoard :
    GaussianInt.toComplex (gauss _ (ofBoard hb h)) = qPermanent A Complex.I := by
  rw [gauss_correct, qPermanent_eq_component_sum hb h]
  unfold sumPhase
  let s := boardSwitch hb h
  let e := Fintype.equivFin (Toggle s)
  let changeIndex := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  refine Fintype.sum_equiv changeIndex _ _ fun x => ?_
  have hcount := eval_ofBoard hb h x
  change phase ((ofBoard hb h).eval x) =
    (Complex.I : ℂ) ^ (cycleChoices s base).count (extendBits s (x ∘ e))
  rw [← hcount]
  exact zpow_natCast _ _

end Board

section Examples

-- Odd pivot with an incident edge.
example : gauss 2 ⟨0, ![1, 0], fun i j => if i = 0 ∧ j = 1 then 1 else 0⟩ = 2 := by
  decide

-- A disconnected even pivot can cancel or double the remaining sum.
example : gauss 2 ⟨0, ![2, 1], fun _ _ => 0⟩ = 0 := by decide
example : gauss 2 ⟨0, ![0, 1], fun _ _ => 0⟩ = ⟨2, 2⟩ := by decide

-- The coupled partner lies past an uncoupled coordinate and has odd unary phase.
example : gauss 3 ⟨0, ![2, 1, 1], fun i j => if (i, j) = (0, 2) ∨ (i, j) = (2, 1)
    then 1 else 0⟩ = ⟨2, 2⟩ := by
  decide

-- Coefficient materialization reduces negative values to the correct residues.
example : gauss 2 ⟨0, ![-1, 1], fun i j => if i = 0 ∧ j = 1 then -1 else 0⟩ = 0 := by
  decide

end Examples

end Quadratic
end QLineGauss.Elimination
