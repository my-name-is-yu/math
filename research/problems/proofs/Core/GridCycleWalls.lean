import Core.SquareCompiler

namespace GridCycleWalls
open Finset Equiv AvoidanceClasses
noncomputable section
open Classical

/-- Symmetric signs are represented by two directions, true for decreasing.
Band indices are nondecreasing functions of the physical coordinates. -/
def Fits {n a b : ℕ} (M : Fin a → Fin b → Option Bool) (p : PermN n)
    (x : Fin n → Fin a) (y : Fin n → Fin b) : Prop :=
  Monotone x ∧ Monotone y ∧ ∀ i j, x i=x j → y (p i)=y (p j) →
    ∃ s, M (x i) (y (p i))=some s ∧
      (i<j → (if s then p j<p i else p i<p j))

def grid {a b : ℕ} (M : Fin a → Fin b → Option Bool) : Family :=
  fun _ => univ.filter (fun p => ∃ x y, Fits M p x y)

structure Triple (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a<b
  bc : b<c

def Mixed {n : ℕ} (p : PermN n) (z : Triple n) : Prop :=
  ¬ (p z.a < p z.b ∧ p z.b < p z.c) ∧ ¬ (p z.c < p z.b ∧ p z.b < p z.a)

def Bounds (i j k t : ℕ) : Prop := min i (min j k) < t ∧ t ≤ max i (max j k)
def cutBy {n : ℕ} (p : PermN n) (z : Triple n) : Bool × ℕ → Prop
  | (false,t) => z.a.val < t ∧ t ≤ z.c.val
  | (true,t) => Bounds (p z.a).val (p z.b).val (p z.c).val t

/-- A mixed triple in one monotone cell is impossible. -/
theorem mixed_separated {n a b : ℕ} {M : Fin a → Fin b → Option Bool} {p : PermN n}
    {x y} (h : Fits M p x y) (z : Triple n) (mix : Mixed p z)
    (xr : x z.a=x z.c) :
    ¬ (y (p z.a)=y (p z.b) ∧ y (p z.b)=y (p z.c)) := by
  rintro ⟨yb,yc⟩
  have xb : x z.a=x z.b := le_antisymm (h.1 z.ab.le) (xr ▸ h.1 z.bc.le)
  obtain ⟨s,ms,ord⟩ := h.2.2 _ _ xb yb
  obtain ⟨t,mt,ord'⟩ := h.2.2 _ _ (xb.symm.trans xr) yc
  rw [←xb,←yb,ms] at mt
  cases Option.some.inj mt
  cases s
  · exact mix.1 ⟨ord z.ab,ord' z.bc⟩
  · exact mix.2 ⟨ord' z.bc,ord z.ab⟩

/-- Each noninitial band has a first coordinate, even with empty bands.
Use a minimum of the coordinates at or above the band. -/
def boundary {n a : ℕ} (f : Fin n → Fin a) (k : Fin a) : ℕ :=
  (insert n ((univ.filter (fun i : Fin n => k ≤ f i)).image Fin.val)).min' (insert_nonempty _ _)

private theorem boundary_between {n a : ℕ} (f : Fin n → Fin a) (hf : Monotone f)
    (i j : Fin n) (lt : f i < f j) :
    i.val < boundary f (f j) ∧ boundary f (f j) ≤ j.val := by
  constructor
  · apply (lt_min'_iff _ _).mpr
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact i.isLt
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact lt_of_not_ge fun no => lt.not_ge ((mem_filter.mp hk).2.trans (hf no))
  · apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨j,by simp,rfl⟩)

def cuts {n a b : ℕ} (x : Fin n → Fin a) (y : Fin n → Fin b) : Finset (Bool × ℕ) :=
  ((univ.filter (fun (i : Fin a) => 0 < i.val)).image (fun i => (false,boundary x i))) ∪
  ((univ.filter (fun (j : Fin b) => 0 < j.val)).image (fun j => (true,boundary y j)))

private theorem boundaries_card (a : ℕ) :
    (univ.filter (fun (i : Fin a) => 0 < i.val)).card = a-1 := by
  cases a with
  | zero => simp
  | succ a =>
    have he : univ.filter (fun (i : Fin (a+1)) => 0 < i.val) = univ.erase 0 := by
      ext i; simp only [mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,Fin.ext_iff,Fin.val_zero]; omega
    rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem cuts_card {n a b : ℕ} (x : Fin n → Fin a) (y : Fin n → Fin b) :
    (cuts x y).card ≤ (a-1)+(b-1) := by
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (congrArg₂ Nat.add (boundaries_card a) (boundaries_card b)))

private theorem values_split {n b : ℕ} (y : Fin n → Fin b) (hy : Monotone y)
    (u v : Fin n) (diff : y u ≠ y v) : ∃ j : Fin b, 0 < j.val ∧
      min u.val v.val < boundary y j ∧ boundary y j ≤ max u.val v.val := by
  rcases lt_or_gt_of_ne diff with h|h
  · have q := boundary_between y hy u v h
    exact ⟨y v, Nat.zero_lt_of_lt h,lt_of_le_of_lt (min_le_left _ _) q.1,q.2.trans (le_max_right _ _)⟩
  · have q := boundary_between y hy v u h
    exact ⟨y u,Nat.zero_lt_of_lt h,lt_of_le_of_lt (min_le_right _ _) q.1,q.2.trans (le_max_left _ _)⟩

theorem cut_hits {n a b : ℕ} {M : Fin a → Fin b → Option Bool} {p : PermN n}
    {x y} (h : Fits M p x y) (z : Triple n) (mix : Mixed p z) :
    ∃ k ∈ cuts x y, cutBy p z k := by
  by_cases eq : x z.a=x z.c
  · have bad := mixed_separated h z mix eq
    by_cases e : y (p z.a)=y (p z.b)
    · obtain ⟨j,hj,lo,hi⟩ := values_split y h.2.1 _ _ (fun k => bad ⟨e,k⟩)
      exact ⟨(true,_),mem_union_right _ (mem_image.mpr ⟨j,by simpa using hj,rfl⟩),by
        change Bounds _ _ _ _; unfold Bounds; omega⟩
    · obtain ⟨j,hj,lo,hi⟩ := values_split y h.2.1 _ _ e
      exact ⟨(true,_),mem_union_right _ (mem_image.mpr ⟨j,by simpa using hj,rfl⟩),by
        change Bounds _ _ _ _; unfold Bounds; omega⟩
  · have lt := lt_of_le_of_ne (h.1 (z.ab.trans z.bc).le) eq
    exact ⟨(false,_),mem_union_left _ (mem_image.mpr ⟨x z.c,by
      simp only [mem_filter,mem_univ,true_and]; exact Nat.zero_lt_of_lt lt,rfl⟩),
      boundary_between x h.1 _ _ lt⟩

/-- Disjoint local defects require distinct grid lines, independently of the signs. -/
theorem exclude {n a b k : ℕ} (M : Fin a → Fin b → Option Bool) (p : PermN n)
    (z : Fin k → Triple n) (bad : ∀ t,Mixed p (z t))
    (sep : ∀ i j t, cutBy p (z i) t → cutBy p (z j) t → i=j)
    (budget : (a-1)+(b-1)<k) : p ∉ grid M n := by
  rintro mem
  obtain ⟨x,y,h⟩ := (mem_filter.mp mem).2
  choose f hf hits using fun i => cut_hits h (z i) (bad i)
  have inj : Function.Injective f := fun i j e => sep i j (f j) (e ▸ hits i) (hits j)
  have bound := Fintype.card_le_of_injective (fun i => (⟨f i,hf i⟩ : ↥(cuts x y)))
    (fun i j e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have := cuts_card x y
  omega

end
end GridCycleWalls
