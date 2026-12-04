import Core.AvoidanceClasses
import Mathlib.Data.Fin.Tuple.Sort
namespace EasyGrid
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {α R : Type*} {n : ℕ} [CommRing R]

/-- The strip index and its orientation from the origin of the geometric grid. -/
structure Axis (α : Type*) where
  strip : α → ℕ
  negative : α → Bool

def key (a : Axis α) (w : Fin n → α) (i : Fin n) :=
  a.strip (w i)*(n+1) + if a.negative (w i) then i.rev.val else i.val

/-- Each strip is read from one end. -/
def Coherent (a : Axis α) := ∀ x y, a.strip x=a.strip y → a.negative x=a.negative y

def back (a : Axis α) (x y : α) : Prop :=
  a.strip y<a.strip x ∨ a.strip y=a.strip x ∧ a.negative y=true

lemma key_lt {a : Axis α} (co : Coherent a) (w : Fin n → α) {i j : Fin n} (ij : i<j) :
    key a w j<key a w i ↔ back a (w i) (w j) := by
  unfold key back
  have f (i : Fin n) (b : Bool) : (if b=true then i.rev.val else i.val)<n+1 := by
    split <;> first | exact Nat.lt_succ_of_lt i.rev.isLt | exact Nat.lt_succ_of_lt i.isLt
  have l (s t x y : ℕ) (xy : x<n+1) (st : s<t) : s*(n+1)+x<t*(n+1)+y := by
    have m := Nat.mul_le_mul_right (n+1) st
    rw [Nat.succ_mul] at m; omega
  rcases lt_trichotomy (a.strip (w j)) (a.strip (w i)) with h|h|h
  · exact iff_of_true (l _ _ _ _ (f j _) h) (Or.inl h)
  · have orient := co _ _ h
    rw [h,orient]; cases a.negative (w i) <;> simp [Fin.rev,ij.not_gt]
    have := i.isLt; have := j.isLt; change i.val<j.val at ij; omega
  · exact iff_of_false (l _ _ _ _ (f i _) h).not_gt (by simp [h.not_gt,h.ne'])

lemma key_inj {a : Axis α} (co : Coherent a) (w : Fin n → α) : Function.Injective (key a w) := by
  intro i j h
  have modKey (k : Fin n) : key a w k%(n+1)=(if a.negative (w k) then k.rev.val else k.val) := by
    unfold key; cases a.negative (w k) <;> simp [Nat.add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt k.isLt)]
  have divKey (k : Fin n) : key a w k/(n+1)=a.strip (w k) := by
    unfold key; rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ _)]
    cases a.negative (w k) <;> simp [Nat.div_eq_of_lt (Nat.lt_succ_of_lt k.isLt)]
  have eq := co _ _ ((divKey i).symm.trans ((congrArg (· / (n+1)) h).trans (divKey j)))
  have em := congrArg (· % (n+1)) h
  rw [modKey,modKey,eq] at em
  cases hd : a.negative (w j) <;> simp [hd] at em
  · exact Fin.ext em
  · exact Fin.rev_injective (Fin.ext em)

def axisRank (a : Axis α) (w : Fin n → α) : PermN n := (Tuple.sort (key a w)).symm
lemma rank_lt (a : Axis α) (co : Coherent a) (w : Fin n → α) (i j : Fin n) :
    axisRank a w i<axisRank a w j ↔ key a w i<key a w j := by
  let f := key a w
  have h := (Tuple.monotone_sort f).strictMono_of_injective ((key_inj co w).comp (Tuple.sort f).injective)
  simpa [axisRank,f,Function.comp_def] using (h.lt_iff_lt (a:=(Tuple.sort f).symm i) (b:=(Tuple.sort f).symm j)).symm

def perm (x y : Axis α) (w : Fin n → α) : PermN n := (axisRank x w).symm.trans (axisRank y w)

def previous (a : Axis α) (w : Fin n → α) (j : Fin n) : ℕ :=
  ∑ i : Fin n, if i<j ∧ back a (w i) (w j) then 1 else 0

theorem axis_sign (a : Axis α) (co : Coherent a) (w : Fin n → α) :
    ((axisRank a w).sign : ℤ) = ∏ j, (-1 : ℤ)^(previous a w j) := by
  rw [MarkedSign.sign_eq, Finset.prod_pow_eq_pow_sum, ←Cumulant.invs_fin,Cumulant.invs,Finset.sum_comm]
  congr 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
  by_cases ij : i<j
  · simp [ij,rank_lt _ co,key_lt co w ij]
  · simp [ij]

theorem word_weight (x y : Axis α) (w : Fin n → α) (A : Matrix (Fin n) (Fin n) R) :
    weight A (perm x y w) = ∏ i,A (axisRank x w i) (axisRank y w i) := by
  unfold weight; rw [←Equiv.prod_comp (axisRank x w) (fun i => A i (perm x y w i))]; simp [perm]

theorem word_term (x y : Axis α) (cx : Coherent x) (cy : Coherent y) (w : Fin n → α)
    (A : Matrix (Fin n) (Fin n) R) :
    PosetDet.term A (perm x y w) = ∏ i, ((-1:R)^(previous x w i+previous y w i) *
       A (axisRank x w i) (axisRank y w i)) := by
  change (((perm x y w).sign : ℤ) : R)*weight A _=_
  rw [word_weight]
  simp only [perm,Perm.sign_trans,Perm.sign_symm,Units.val_mul,axis_sign x cx,axis_sign y cy]
  push_cast
  simp only [pow_add,prod_mul_distrib]; ring

/-- Ungridded sums use an injective representative language at the given length. -/
theorem language_sum [Fintype α] [DecidableEq α] (x y : Axis α) (L : Finset (Fin n → α))
    (one : Set.InjOn (perm (n:=n) x y) (L : Set (Fin n → α))) (f : PermN n → R) :
    ∑ σ ∈ L.image (perm x y), f σ = ∑ w ∈ L, f (perm x y w) := sum_image one

theorem coordinate (a : Axis α) (co : Coherent a) (w : Fin n → α) (i : Fin n) :
    (axisRank a w i).val =
      (univ.filter (fun j => key a w j < key a w i)).card := by
  have h : (univ.filter (fun j => key a w j < key a w i)).map (axisRank a w).toEmbedding =
      Iio (axisRank a w i) := by
    ext j; simp [mem_map_equiv,←rank_lt a co w]
  rw [← card_map (axisRank a w).toEmbedding,h,Fin.card_Iio]

def histogram [DecidableEq α] (w : Fin n → α) (j : Fin n) (c : α) :=
  (univ.filter (fun i => i<j ∧ w i=c)).card

theorem previous_counts [Fintype α] [DecidableEq α] (a : Axis α) (w : Fin n → α) (j : Fin n) :
    previous a w j = ∑ c, if back a c (w j) then histogram w j c else 0 := by
  unfold previous
  rw [←sum_fiberwise univ w (fun i => if i<j ∧ back a (w i) (w j) then 1 else 0)]
  apply sum_congr rfl; intro c _
  by_cases h : back a c (w j)
  · simp only [h,if_true,histogram,card_eq_sum_ones,sum_filter]
    apply sum_congr rfl; intro i _
    by_cases he : w i=c <;> simp [he,h]
  · simp only [h,if_false,sum_filter]; apply sum_eq_zero
    intro i _; by_cases he : w i=c <;> simp [he,h]


def lowerCount (a : Axis α) (w : Fin n → α) (j : Fin n) :=
  (univ.filter (fun i => a.strip (w i)<a.strip (w j))).card
def beforeCount (a : Axis α) (w : Fin n → α) (j : Fin n) :=
  (univ.filter (fun i => a.strip (w i)=a.strip (w j) ∧ i<j)).card
def afterCount (a : Axis α) (w : Fin n → α) (j : Fin n) :=
  (univ.filter (fun i => a.strip (w i)=a.strip (w j) ∧ j < i)).card

/-- Absolute coordinate used by the transfer. The second summand is computable
from the prefix contents and the guessed total contents of the strip. -/
theorem coordinate_counts (a : Axis α) (co : Coherent a) (w : Fin n → α) (j : Fin n) :
    (axisRank a w j).val = lowerCount a w j +
       if a.negative (w j) then afterCount a w j else beforeCount a w j := by
  rw [coordinate a co w j]; unfold lowerCount afterCount beforeCount
  split <;> rename_i s
  all_goals
    simp only [card_eq_sum_ones,sum_filter,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    rcases lt_trichotomy i j with h|rfl|h
    · have neq := h.ne
      have lt : key a w i < key a w j ↔ ¬back a (w i) (w j) := by
        rw [← key_lt co w h]
        have kn := (key_inj co w).ne neq
        omega
      simp only [lt]; simp [back,s,h,h.not_gt]; split_ifs <;> omega
    · simp
    · simp only [key_lt co w h]
      by_cases same : a.strip (w i)=a.strip (w j)
      · have sg := co _ _ same; simp [back,same,sg,s,h,h.not_gt]
      · simp [back,same,h,h.not_gt]

/-- A weighted finite-state recurrence. The state can contain the automaton
state and the vector of used letters, with the final counts fixed outside it. -/
def transfer {Q : Type*} [Fintype α] (step : Q → α → Q) (val : Q → α → R)
    (finish : Q → R) : ℕ → Q → R
  | 0, q => finish q
  | m+1, q => ∑ c, val q c * transfer step val finish m (step q c)

def runWord {Q : Type*} (step : Q → α → Q) (val : Q → α → R) (finish : Q → R) :
    (m : ℕ) → Q → (Fin m → α) → R
  | 0, q, _ => finish q
  | m+1, q, w => val q (w 0) * runWord step val finish m (step q (w 0)) (Fin.tail w)

theorem transfer_eq {Q : Type*} [Fintype α] (step : Q → α → Q) (val : Q → α → R)
    (finish : Q → R) (m : ℕ) (q : Q) :
    transfer step val finish m q = ∑ w, runWord step val finish m q w := by
  induction m generalizing q with
  | zero => simp [transfer,runWord]
  | succ m ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (m+1) => α)).sum_comp]
    simp [Fintype.sum_prod_type,transfer,ih,mul_sum,runWord,Fin.consEquiv]

/-- A 0/1 permutation matrix reads out membership of its own permutation. -/
def probe (σ : PermN n) : Matrix (Fin n) (Fin n) ℤ := fun i j => if σ i=j then 1 else 0

theorem weight_probe (σ τ : PermN n) : weight (probe σ) τ = if τ=σ then 1 else 0 := by
  unfold weight probe; rw [prod_ite_zero]
  by_cases h : τ=σ
  · simp [h]
  · have ne : ¬ ∀ i, σ i=τ i := fun he => h (Equiv.ext he).symm
    simp [h,ne]

theorem per_probe (C : Finset (PermN n)) (σ : PermN n) :
    perC C (probe σ) = if σ ∈ C then 1 else 0 := by simp [perC,weight_probe]

theorem det_probe (C : Finset (PermN n)) (σ : PermN n) :
    detC C (probe σ) = if σ ∈ C then (σ.sign : ℤ) else 0 := by
  unfold detC
  have t (τ : PermN n) : PosetDet.term (probe σ) τ = if τ=σ then (τ.sign:ℤ) else 0 := by
    change (τ.sign:ℤ) * weight (probe σ) τ=_
    rw [weight_probe]; split <;> simp
  simp_rw [t]; simp

end
end EasyGrid
