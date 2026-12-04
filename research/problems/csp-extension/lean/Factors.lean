import Encode

namespace WeightedCSP.Factors

open Finset Groundwork

/-- An ordered table may have equal endpoints. Parallel factors have distinct
indices in Fin m. Unary factors use only the diagonal of a loop table. -/
structure Factor (v n : ℕ) where
  lo : Fin v
  hi : Fin v
  ordered : lo≤hi
  weight : Fin n → Fin n → ℤ

variable {v n m : ℕ}

def binary (a b : Fin v) (f : Fin n → Fin n → ℤ) : Factor v n :=
  if h : a≤b then ⟨a,b,h,f⟩ else ⟨b,a,le_of_not_ge h,fun u t => f t u⟩

def unary (a : Fin v) (f : Fin n → ℤ) : Factor v n := ⟨a,a,le_rfl,fun u _ => f u⟩

def eval (F : Factor v n) (z : Fin v → Fin n) := F.weight (z F.lo) (z F.hi)
theorem eval_binary (a b : Fin v) (f : Fin n → Fin n → ℤ) (z) :
    eval (binary a b f) z = f (z a) (z b) := by unfold binary eval; split <;> rfl
theorem eval_unary (a : Fin v) (f : Fin n → ℤ) (z) :
    eval (unary a f) z = f (z a) := rfl

abbrev Tables (v n m : ℕ) := Fin m → Factor v n

def value (F : Tables v n m) := ∑ z : Fin v → Fin n, ∏ j, eval (F j) z
def OccurrenceLE (F : Tables v n m) (d : ℕ) : Prop :=
  ∀ a, (univ.filter fun j => (F j).lo=a ∨ (F j).hi=a).card ≤ d
def BitsLE (F : Tables v n m) (w : ℕ) : Prop :=
  ∀ j u t, |(F j).weight u t| ≤ (2:ℤ)^w

def occupied (F : Tables v n m) (a b : Fin v) : Bool :=
  decide (∃ j, ((F j).lo,(F j).hi)=(min a b,max a b))

def cell (F : Tables v n m) (a b : Fin v) (u t : Fin n) :=
  ∏ j, if ((F j).lo,(F j).hi)=(a,b) then (F j).weight u t else 1

def normalize (F : Tables v n m) : Instance v n where
  adjacent := occupied F
  symm a b := by simp only [occupied,min_comm a b,max_comm a b]
  unary a u := cell F a a u u
  table := cell F

theorem use_cell (F : Tables v n m) {a b : Fin v} (h : a<b) (u t : Fin n) :
    (if occupied F a b then cell F a b u t else 1) = cell F a b u t := by
  by_cases ex : ∃ j, ((F j).lo,(F j).hi)=(a,b)
  · simp only [occupied,min_eq_left h.le,max_eq_right h.le,ex,decide_true,if_true]
  · simp only [occupied,min_eq_left h.le,max_eq_right h.le,ex,decide_false,Bool.false_eq_true,if_false]
    symm; apply prod_eq_one; intro j _; exact if_neg (fun h => ex ⟨j,h⟩)

theorem cell_eval (F : Tables v n m) (a b : Fin v) (z : Fin v → Fin n) :
    cell F a b (z a) (z b) =
      ∏ j, if (a,b)=((F j).lo,(F j).hi) then eval (F j) z else 1 := by
  apply prod_congr rfl
  intro j _
  by_cases h : (a,b)=((F j).lo,(F j).hi)
  · cases h; simp [eval]
  · simp [h,Ne.symm h]

theorem one_cell (a b : Fin v) (hab : a≤b) (c : ℤ) :
    (∏ i : Fin v, if (i,i)=(a,b) then c else 1) *
    (∏ p ∈ pairs (Fin v), if p=(a,b) then c else 1) = c := by
  by_cases h : a=b
  · subst b
    have id (i : Fin v) : (i,i)=(a,a) ↔ i=a := by simp
    simp [id,pairs]
  · have id (i : Fin v) : (i,i)≠(a,b) := by simp; grind
    have mem : (a,b)∈pairs (Fin v) := by simpa [pairs] using lt_of_le_of_ne hab h
    simp [id,mem]

theorem normalize_value (F : Tables v n m) : (normalize F).value = value F := by
  unfold Instance.value value
  apply sum_congr rfl
  intro z _
  change (∏ a, cell F a a (z a) (z a)) *
    (∏ p ∈ pairs (Fin v), if occupied F p.1 p.2 then cell F p.1 p.2 (z p.1) (z p.2) else 1) = _
  have localProd := Finset.prod_congr (s₁:=pairs (Fin v)) rfl fun p hp =>
    (use_cell F (by simpa [pairs] using hp : p.1<p.2) (z p.1) (z p.2)).trans (cell_eval F p.1 p.2 z)
  rw [localProd]
  simp only [cell_eval]
  rw [Finset.prod_comm (s:=univ) (t:=univ),Finset.prod_comm (s:=pairs (Fin v)) (t:=univ),←prod_mul_distrib]
  exact prod_congr rfl fun j _ => one_cell (F j).lo (F j).hi (F j).ordered _

theorem normalize_bits (F : Tables v n m) {w : ℕ} (hw : BitsLE F w) :
    (normalize F).BitsLE (w*m) := by
  have bound (a b : Fin v) (u t : Fin n) : |cell F a b u t| ≤ (2:ℤ)^(w*m) := by
    unfold cell
    rw [Finset.abs_prod, pow_mul]
    calc _ ≤ ∏ _ : Fin m, (2:ℤ)^w := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => by
           split
           · exact hw j u t
           · simpa using one_le_pow₀ (n:=w) (by norm_num : (1:ℤ)≤2)
         _ = _ := by simp
  exact ⟨fun a u => bound a a u u, bound⟩

theorem normalize_degree (F : Tables v n m) {d : ℕ} (hd : OccurrenceLE F d) :
    (normalize F).DegreeLE d := by
  intro a
  let S := univ.filter fun j => (F j).lo=a ∨ (F j).hi=a
  let other (j : Fin m) := if (F j).lo=a then (F j).hi else (F j).lo
  apply le_trans (b:= (S.image other).card) (Finset.card_le_card ?_) (Finset.card_image_le.trans (hd a))
  intro b hb
  obtain ⟨ba,h⟩ := mem_filter.mp hb
  change decide (∃ j, ((F j).lo,(F j).hi)=(min a b,max a b)) = true at h
  obtain ⟨j,hj⟩ := of_decide_eq_true h
  have lo := congrArg Prod.fst hj
  have hi := congrArg Prod.snd hj
  rcases le_total a b with ab|ab
  · simp [min_eq_left ab,max_eq_right ab] at lo hi
    exact mem_image.mpr ⟨j,by simp [S,lo],by simp [other,lo,hi]⟩
  · simp [min_eq_right ab,max_eq_left ab] at lo hi
    have ne := (mem_erase.mp ba).1
    exact mem_image.mpr ⟨j,by simp [S,hi],by simp [other,lo,ne]⟩

theorem factor_count (F : Tables v n m) {d : ℕ} (hd : OccurrenceLE F d) : m≤v*d := by
  have h (a : Fin v) : (∑ j : Fin m, if (F j).lo=a then 1 else 0) ≤ d := by
    rw [← Finset.sum_filter]
    simpa using (Finset.card_le_card (show (univ.filter fun j => (F j).lo=a) ⊆
      univ.filter fun j => (F j).lo=a ∨ (F j).hi=a by intro j hj; simp_all)).trans (hd a)
  have hh := Finset.sum_le_sum (s:=univ) fun a _ => h a
  rw [Finset.sum_comm] at hh
  simpa using hh

end WeightedCSP.Factors
