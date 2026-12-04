import Core.AvoidanceClasses

namespace ClassCellAudit

/-- Pattern occurrences preserve and reflect the complete strict order of values. -/
def Occurs {k n : ℕ} (τ : Fin k → ℕ) (p : Fin n → ℕ) : Prop :=
  ∃ row : Fin k → Fin n, StrictMono row ∧ ∀ i j, τ i < τ j ↔ p (row i) < p (row j)

theorem perm_occurs_iff {k n : ℕ} (τ : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)) :
    Occurs (fun i => (τ i).val) (fun i => (p i).val) ↔ 0 < PatternLayers.occ τ p := by
  rw [AvoidanceClasses.occurs_iff]
  constructor
  · rintro ⟨r,hr,ord⟩
    refine ⟨r, fun j => p (r (τ.symm j)), hr, ?_, fun i => by simp⟩
    intro i j h
    exact (ord _ _).1 (by simpa using h : (τ (τ.symm i)).val < (τ (τ.symm j)).val)
  · rintro ⟨r,f,hr,hf,eq⟩
    refine ⟨r,hr,fun i j => ?_⟩
    change τ i < τ j ↔ p (r i) < p (r j)
    rw [eq,eq,hf.lt_iff_lt]

def Decreases {k : ℕ} (τ : Fin k → ℕ) (d : ℕ) : Prop :=
  ∃ r : Fin d → Fin k, StrictMono r ∧ StrictAnti (τ ∘ r)

def IncColors {C : Type*} {n : ℕ} (p : Fin n → ℕ) (col : Fin n → C) : Prop :=
  ∀ ⦃i j⦄, i < j → col i = col j → p i ≤ p j

theorem cell_test_iff {n k d : ℕ} {E C : Type*} [Fintype C]
    {τ : Fin k → ℕ} {p : Fin n → ℕ} (viol : E → Prop)
    (small : Fintype.card C < d) (bad : Decreases τ d)
    (good : (∀ e, ¬ viol e) → ∃ col : Fin n → C, IncColors p col)
    (marks : ∀ e, viol e → ∃ row : Fin k → Fin n, ∃ val : ℕ → ℕ,
      StrictMono row ∧ StrictMono val ∧ ∀ i, p (row i) = val (τ i)) :
    (¬ Occurs τ p) ↔ ∀ e, ¬ viol e := by
  constructor
  · intro no e he
    obtain ⟨r,v,hr,hv,eq⟩ := marks e he
    exact no ⟨r,hr,fun i j => by simp only [eq, hv.lt_iff_lt]⟩
  · rintro clean ⟨r,hr,order⟩
    obtain ⟨f,hf,down⟩ := bad
    obtain ⟨c,hc⟩ := good clean
    have inj : Function.Injective (fun i => c (r (f i))) := by
      intro i j h
      rcases lt_trichotomy i j with hlt|heq|hgt
      · exact False.elim ((not_lt_of_ge (hc (hr (hf hlt)) h)) ((order _ _).1 (down hlt)))
      · exact heq
      · exact False.elim ((not_lt_of_ge (hc (hr (hf hgt)) h.symm)) ((order _ _).1 (down hgt)))
    simpa using (not_le_of_gt small) (by simpa using Fintype.card_le_of_injective _ inj)

private noncomputable def level {α : Type*} (r : α → α → Prop) (x : α) : Fin 3 :=
  open Classical in
  if ∃ a b, r a b ∧ r b x then 2 else if ∃ a, r a x then 1 else 0

private theorem level_rises {α : Type*} (r : α → α → Prop)
    (bound : ∀ a b c d, r a b → r b c → r c d → False) {x y : α} (h : r x y) :
    level r x < level r y := by
  classical
  have hx : ¬ ∃ a b, r a b ∧ r b x := fun ⟨a,b,ab,bx⟩ => bound a b x y ab bx h
  have hy : ∃ a, r a y := ⟨x,h⟩
  by_cases g : ∃ a, r a x
  · obtain ⟨a,ha⟩ := g
    have gy : ∃ a b, r a b ∧ r b y := ⟨a,x,ha,h⟩
    simp [level,hx,gy,show ∃ a, r a x from ⟨a,ha⟩]
  · simp only [level, if_neg hx, if_neg g, if_pos hy]
    split <;> decide

/-- No four successive increasing or decreasing values in a subsequence. -/
theorem erdos_szekeres_three {n : ℕ} (p : Fin n → ℕ) (inj : Function.Injective p)
    (up : ∀ a b c d : Fin n, a < b → b < c → c < d →
      p a < p b → p b < p c → p c < p d → False)
    (down : ∀ a b c d : Fin n, a < b → b < c → c < d →
      p b < p a → p c < p b → p d < p c → False) : n ≤ 9 := by
  let U := fun a b : Fin n => a < b ∧ p a < p b
  let D := fun a b : Fin n => a < b ∧ p b < p a
  have hu {x y} (h : U x y) : level U x < level U y := level_rises U (fun a b c d ab bc cd => up a b c d ab.1 bc.1 cd.1 ab.2 bc.2 cd.2) h
  have hd {x y} (h : D x y) : level D x < level D y := level_rises D (fun a b c d ab bc cd => down a b c d ab.1 bc.1 cd.1 ab.2 bc.2 cd.2) h
  let f := fun x => (level U x, level D x)
  have sep {a b : Fin n} (ab : a < b) : f a ≠ f b := by
    intro eq
    rcases lt_or_gt_of_ne (inj.ne ab.ne) with lt|gt
    · exact (hu ⟨ab,lt⟩).ne (congrArg Prod.fst eq)
    · exact (hd ⟨ab,gt⟩).ne (congrArg Prod.snd eq)
  have fi : Function.Injective f := by
    intro a b h
    rcases lt_trichotomy a b with l|e|g
    · exact (sep l h).elim
    · exact e
    · exact (sep g h.symm).elim
  simpa using Fintype.card_le_of_injective f fi

end ClassCellAudit
