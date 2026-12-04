import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic

namespace PermanentMod.Classes39

variable {k n d h : ℕ}

/-- Order-isomorphic subsequence, with array values represented by natural numbers. -/
def Occurs (τ : Fin k → ℕ) (p : Fin n → ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, τ i < τ j ↔ p (f i) < p (f j)

def Decreases (τ : Fin k → ℕ) (d : ℕ) : Prop :=
  ∃ s : Fin d → Fin k, StrictMono s ∧ StrictAnti (τ ∘ s)

def IncColors {C : Type*} (p : Fin n → ℕ) (col : Fin n → C) : Prop :=
  ∀ i j, i < j → p j < p i → col i ≠ col j

theorem height_excludes {C : Type*} [Fintype C]
    {τ : Fin k → ℕ} {p : Fin n → ℕ} {col : Fin n → C}
    (small : Fintype.card C < d) (bad : Decreases τ d) (ok : IncColors p col) :
    ¬ Occurs τ p := by
  rintro ⟨f,hf,ord⟩
  obtain ⟨s,hs,down⟩ := bad
  have sep {i j : Fin d} (hij : i < j) : col (f (s i)) ≠ col (f (s j)) :=
    ok _ _ (hf (hs hij)) ((ord _ _).mp (down hij))
  have hinj : Function.Injective (fun i => col (f (s i))) := by
    intro i j eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact (sep lt eq).elim
    · exact eq'
    · exact (sep gt eq.symm).elim
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

/-- Nonadjacent cells have no inversion. Even cells are increasing; odd cells
have at most h increasing colors. Global colors are none, some 0,...,some (h-1). -/
theorem stair_colors (p : Fin n → ℕ) (cell : Fin n → ℕ) (tag : Fin n → Fin h)
    (near : ∀ i j, i<j → p j<p i → cell i ≤ cell j+1 ∧ cell j ≤ cell i+1)
    (inside : ∀ i j, i<j → p j<p i → cell i=cell j →
      cell i % 2 = 1 ∧ tag i ≠ tag j) :
    IncColors p (fun i => if cell i % 2 = 0 then none else some (tag i)) := by
  intro i j ij desc eq
  obtain ⟨a,b⟩ := near i j ij desc
  by_cases hi : cell i%2=0
  · by_cases hj : cell j%2=0
    · have hx := inside i j ij desc (by omega)
      omega
    · simp [hi,hj] at eq
  · by_cases hj : cell j%2=0
    · simp [hi,hj] at eq
    · have hx := inside i j ij desc (by omega)
      exact hx.2 (by simpa [hi,hj] using eq)

/-- The selected labelled arcs have the row order and column ranks of τ. -/
theorem marked_occurs {τ : Fin k → ℕ} {p : Fin n → ℕ}
    (row : Fin k → Fin n) (val : ℕ → ℕ)
    (rows : StrictMono row) (cols : StrictMono val)
    (selected : ∀ i, p (row i) = val (τ i)) : Occurs τ p := by
  refine ⟨row,rows,?_⟩
  intro i j
  rw [selected,selected,cols.lt_iff_lt]

theorem cell_test_iff {E C : Type*} [Fintype C]
    {τ : Fin k → ℕ} {p : Fin n → ℕ} (viol : E → Prop)
    (small : Fintype.card C < d) (bad : Decreases τ d)
    (good : (∀ e, ¬ viol e) → ∃ col : Fin n → C, IncColors p col)
    (marks : ∀ e, viol e → ∃ row : Fin k → Fin n, ∃ val : ℕ → ℕ,
      StrictMono row ∧ StrictMono val ∧ ∀ i, p (row i)=val (τ i)) :
    (¬ Occurs τ p) ↔ ∀ e, ¬ viol e := by
  constructor
  · intro no e he
    obtain ⟨row,val,hr,hv,ha⟩ := marks e he
    exact no (marked_occurs row val hr hv ha)
  · intro hg
    obtain ⟨col,hc⟩ := good hg
    exact height_excludes small bad hc

/-- A nontrivial direct cut (asc=true) or skew cut of the pattern. -/
def HasCut (τ : Fin k → ℕ) (asc : Bool) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < k ∧ ∀ i j : Fin k, i.val < a → a ≤ j.val →
    if asc then τ i < τ j else τ j < τ i

theorem one_cut_absent (τ : Fin k → ℕ) : ¬ HasCut τ true ∨ ¬ HasCut τ false := by
  classical
  by_cases hh : HasCut τ true
  · right
    obtain ⟨a,ha,hk,h⟩ := hh
    rintro ⟨b,hb,hl,g⟩
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨k-1,by omega⟩
    have u : τ i < τ j := h i j (by dsimp [i]; omega) (by dsimp [j]; omega)
    have v : τ j < τ i := g i j (by dsimp [i]; omega) (by dsimp [j]; omega)
    omega
  · exact Or.inl hh

/-- A mixed occurrence across separated blocks would split the pattern. -/
theorem no_mixed (τ : Fin k → ℕ) (p : Fin n → ℕ) (asc : Bool) (b : ℕ)
    (sep : ∀ i j : Fin n, i.val < b → b ≤ j.val →
      if asc then p i < p j else p j < p i)
    (hcut : ¬ HasCut τ asc) (f : Fin k → Fin n)
    (ord : ∀ i j, τ i < τ j ↔ p (f i) < p (f j))
    {a : ℕ} (ha : 0 < a) (hk : a < k)
    (sides : ∀ i : Fin k, i.val < a ↔ (f i).val < b) : False := by
  apply hcut
  refine ⟨a,ha,hk,?_⟩
  intro i j hi hj
  have x := (sides i).1 hi
  have y : b ≤ (f j).val := by
    have := (sides j).2
    omega
  have z := sep (f i) (f j) x y
  cases asc
  · exact (ord j i).2 z
  · exact (ord i j).2 z

/-- The union of two 321-free choices, each split into two increasing
colors, cannot contain a decreasing sequence of length five. -/
theorem two_good_obstruction {τ : Fin k → ℕ} {p : Fin n → ℕ}
    (bad : Decreases τ 5) (owner reflColor : Fin n → Bool)
    (pure : ∀ i j, i < j → p j < p i → owner i = owner j →
      reflColor i ≠ reflColor j) : ¬ Occurs τ p := by
  apply height_excludes (C := Bool × Bool) (col := fun i => (owner i,reflColor i))
    (by decide) bad
  intro i j ij rev eq
  exact pure i j ij rev (congrArg Prod.fst eq) (congrArg Prod.snd eq)

#print axioms one_cut_absent
#print axioms no_mixed
#print axioms two_good_obstruction
#print axioms height_excludes
#print axioms stair_colors
#print axioms marked_occurs
#print axioms cell_test_iff

end PermanentMod.Classes39
