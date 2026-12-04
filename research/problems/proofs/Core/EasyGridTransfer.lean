import Core.EasyGridWords
namespace EasyGrid
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {α Q R : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [CommRing R]

def used (w : Fin n → α) (t : ℕ) (c : α) : ℕ :=
  ∑ i, if i.val<t ∧ w i=c then 1 else 0

def select (b : α → ℕ) (P : α → Prop) := ∑ c, if P c then b c else 0

theorem select_used (w : Fin n → α) (t : ℕ) (P : α → Prop) :
    select (used w t) P = ∑ i, if i.val<t ∧ P (w i) then 1 else 0 := by
  unfold select
  rw [←sum_fiberwise univ w (fun i => if i.val<t ∧ P (w i) then 1 else 0)]
  apply sum_congr rfl; intro c _
  by_cases h : P c <;> simp only [h,if_true,if_false,used,sum_filter]
  · apply sum_congr rfl; intro i _; by_cases e : w i=c <;> simp [e,h]
  · symm; apply sum_eq_zero; intro i _; by_cases e : w i=c <;> simp [e,h]

def advance (b : α → ℕ) (c : α) : α → ℕ := fun z => b z + if c=z then 1 else 0

omit [Fintype α] in
@[simp] theorem used_zero (w : Fin n → α) : used w 0 = 0 := by ext; simp [used]
omit [Fintype α] in
theorem used_succ (w : Fin n → α) (j : Fin n) :
    used w (j.val+1) = advance (used w j.val) (w j) := by
  funext z
  have h (i : Fin n) : (if i.val<j.val+1 ∧ w i=z then 1 else 0 : ℕ) =
      (if i.val<j.val ∧ w i=z then 1 else 0) + if i=j then (if w j=z then 1 else 0) else 0 := by
    by_cases e : i=j
    · subst i; simp
    · have ne := Fin.val_ne_of_ne e
      have lt : i.val<j.val+1 ↔ i.val<j.val := by omega
      simp [lt,e]
  simp only [used,advance,h,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def cursor (a : Axis α) (H b : α → ℕ) (c : α) : ℕ :=
  let same := fun d => a.strip d=a.strip c
  select H (fun d => a.strip d<a.strip c) +
    if a.negative c then select H same - select b same - 1 else select b same

theorem cursor_eq (a : Axis α) (co : Coherent a) (w : Fin n → α) (j : Fin n) :
    cursor a (used w n) (used w j.val) (w j) = (axisRank a w j).val := by
  have ident (i : Fin n) : (if a.strip (w i)=a.strip (w j) then 1 else 0 : ℕ) =
      (if a.strip (w i)=a.strip (w j) ∧ i<j then 1 else 0) +
      (if a.strip (w i)=a.strip (w j) ∧ j < i then 1 else 0) + (if i=j then 1 else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.not_gt,h.ne]
    · simp
    · simp [h,h.not_gt,h.ne']
  have total := congrArg (fun g : Fin n → ℕ => ∑ i,g i) (funext ident)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at total
  rw [coordinate_counts a co]
  simp only [cursor,select_used,Fin.isLt,true_and,lowerCount,beforeCount,afterCount,
    card_eq_sum_ones,sum_filter]
  congr 1
  cases a.negative (w j) <;> simp only [Bool.false_eq_true,if_false,if_true]
  · apply sum_congr rfl; intro i _; by_cases h : a.strip (w i)=a.strip (w j) <;> simp [h, -Fin.val_fin_lt, Fin.lt_def]
  · have hh : ∀ u v t : ℕ, u = v+t+1 → u-v-1=t := by omega
    apply hh; calc
      _ = _ := by
        convert! total using 1
      _ = _ := by
        congr 2
        apply sum_congr rfl; intro i _
        by_cases h : a.strip (w i)=a.strip (w j) <;> simp [h, -Fin.val_fin_lt, Fin.lt_def]

theorem back_eq (a : Axis α) (w : Fin n → α) (j : Fin n) :
    select (used w j.val) (fun c => back a c (w j)) = previous a w j := by
  rw [select_used]; rfl

omit [Fintype α] [DecidableEq α] in
theorem run_trace (step : Q → α → Q) (val : Q → α → R) (finish : Q → R)
    (m : ℕ) (w : Fin m → α) (s : Fin (m+1) → Q)
    (h : ∀ i : Fin m, s i.succ = step (s i.castSucc) (w i)) :
    runWord step val finish m (s 0) w =
    (∏ i, val (s i.castSucc) (w i)) * finish (s (Fin.last m)) := by
  induction m with
  | zero => simp [runWord]
  | succ m ih =>
    have hz : s ((0 : Fin (m+1)).succ) = step (s 0) (w 0) := h 0
    rw [runWord, ←hz, Fin.prod_univ_succ]
    have e := ih (Fin.tail w) (Fin.tail s) (fun i => h i.succ)
    simpa [Fin.tail, mul_assoc] using congrArg (val (s 0) (w 0) * ·) e


def readPrefix (step : Q → α → Q) (q : Q) (w : Fin n → α) : ℕ → Q
  | 0 => q
  | t+1 => if h : t<n then step (readPrefix step q w t) (w ⟨t,h⟩) else readPrefix step q w t

def gridStep (step : Q → α → Q) (v : Q × (α → ℕ)) (c : α) :=
  (step v.1 c,advance v.2 c)

def access (A : Matrix (Fin n) (Fin n) R) (i j : ℕ) : R :=
  if hi : i<n then if hj : j<n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def edgeValue (signed : Bool) (x y : Axis α) (H : α → ℕ) (A : Matrix (Fin n) (Fin n) R)
    (v : Q × (α → ℕ)) (c : α) :=
  (if signed then (-1:R)^(select v.2 (fun d => back x d c)+select v.2 (fun d => back y d c))
   else 1) * access A (cursor x H v.2 c) (cursor y H v.2 c)

def finalValue (H : α → ℕ) (accept : Set Q) (v : Q × (α → ℕ)) : R :=
  if v.1 ∈ accept ∧ v.2=H then 1 else 0

def summand (signed : Bool) (A : Matrix (Fin n) (Fin n) R) (p : PermN n) : R :=
  if signed then PosetDet.term A p else weight A p

theorem grid_run (signed : Bool) (x y : Axis α) (cx : Coherent x) (cy : Coherent y)
    (H : α → ℕ) (A : Matrix (Fin n) (Fin n) R) (step : Q → α → Q) (q : Q) (accept : Set Q)
    (w : Fin n → α) :
    runWord (gridStep step) (edgeValue signed x y H A) (finalValue H accept) n (q,0) w =
    if readPrefix step q w n ∈ accept ∧ used w n=H then summand signed A (perm x y w) else 0 := by
  let st (t : Fin (n+1)) : Q × (α → ℕ) := (readPrefix step q w t.val, used w t.val)
  have hz : st 0 = (q,0) := by simp [st,readPrefix]
  have transition (i : Fin n) : st i.succ = gridStep step (st i.castSucc) (w i) := by
    simp [st,Fin.val_succ,readPrefix,i.isLt,gridStep,used_succ w i]
  rw [←hz,run_trace _ _ _ _ _ st transition]
  simp only [finalValue,st,Fin.val_last]
  by_cases good : readPrefix step q w n ∈ accept ∧ used w n=H
  · simp only [good]; obtain rfl := good.2
    cases signed
    · simp [edgeValue,cursor_eq _ cx,cursor_eq _ cy,access,summand,word_weight]
    · simp [edgeValue,cursor_eq _ cx,cursor_eq _ cy,access,back_eq,summand,word_term _ _ cx cy]
  · simp [good]

def fiberWords (H : α → ℕ) (step : Q → α → Q) (q : Q) (accept : Set Q) (n : ℕ) :=
  univ.filter (fun w : Fin n → α => readPrefix step q w n ∈ accept ∧ used w n=H)

/-- Exact signed or unsigned restricted sum on one content fiber of an
unambiguous geometric word language. Abstract automaton states may be finite. -/
theorem grid_transfer (signed : Bool) (x y : Axis α) (cx : Coherent x) (cy : Coherent y)
    (H : α → ℕ) (A : Matrix (Fin n) (Fin n) R) (step : Q → α → Q) (q : Q) (accept : Set Q)
    (one : Set.InjOn (perm x y) (fiberWords H step q accept n : Set (Fin n → α))) :
    transfer (gridStep step) (edgeValue signed x y H A) (finalValue H accept) n (q,0) =
      ∑ p ∈ (fiberWords H step q accept n).image (perm x y), summand signed A p := by
  rw [transfer_eq,language_sum _ _ _ one]
  simp only [grid_run _ _ _ cx cy,fiberWords,sum_filter]


def accepted (step : Q → α → Q) (q : Q) (accept : Set Q) (n : ℕ) :=
  univ.filter (fun w : Fin n → α => readPrefix step q w n ∈ accept)

/-- Whole ungridded class, with globally unique representatives. The caller may
use all weak compositions as the content set without generating any words. -/
theorem grid_evaluation (signed : Bool) (x y : Axis α) (cx : Coherent x) (cy : Coherent y)
    (A : Matrix (Fin n) (Fin n) R) (step : Q → α → Q) (q : Q) (accept : Set Q)
    (counts : Finset (α → ℕ)) (covers : ∀ w ∈ accepted step q accept n, used w n ∈ counts)
    (C : Finset (PermN n)) (image : (accepted step q accept n).image (perm x y) = C)
    (one : Set.InjOn (perm x y) (accepted step q accept n : Set (Fin n → α))) :
    (∑ H ∈ counts, transfer (gridStep step) (edgeValue signed x y H A)
       (finalValue H accept) n (q,0)) = if signed then detC C A else perC C A := by
  simp_rw [transfer_eq, grid_run _ _ _ cx cy]
  rw [sum_comm,←image]
  trans ∑ w ∈ accepted step q accept n, summand signed A (perm x y w)
  · rw [accepted,sum_filter]; apply sum_congr rfl; intro w _
    by_cases ok : readPrefix step q w n ∈ accept
    · have hit := covers w (by simp [accepted,ok])
      simp [ok,hit]
    · simp [ok]
  · rw [←language_sum _ _ _ one]; cases signed <;> rfl

end
end EasyGrid
