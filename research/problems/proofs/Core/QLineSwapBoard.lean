import Core.QLineSwapLocal

namespace QLineSwap
open Finset

/-- Each new line is indexed by its nonzero position within the local block. -/
abbrev Shadow := {i : Fin 5 // i ≠ 0}
abbrev Line (n : ℕ) := Fin n ⊕ Shadow

variable {n : ℕ}

def place (a : Fin n) (i : Fin 5) : Line n :=
  if h : i = 0 then .inl a else .inr ⟨i, h⟩

@[simp] theorem place_zero (a : Fin n) : place a 0 = .inl a := by simp [place]
@[simp] theorem place_shadow (a : Fin n) (i : Shadow) : place a i = .inr i := by
  simp [place, i.property]

theorem place_injective (a : Fin n) : Function.Injective (place a) := by
  intro i j e
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [place, hi, hj] at e ⊢
  exact e

def localIndex (a : Fin n) : Line n → Option (Fin 5)
  | .inl x => if x = a then some 0 else none
  | .inr j => some j

@[simp] theorem localIndex_place (a : Fin n) (j : Fin 5) :
    localIndex a (place a j) = some j := by
  by_cases h : j = 0 <;> simp [place, h, localIndex]

theorem localIndex_some (a : Fin n) (x : Line n) (j : Fin 5) :
    localIndex a x = some j ↔ x = place a j := by
  constructor
  · cases x with
    | inl x =>
      by_cases e : x = a <;> simp [localIndex, e]
      rintro rfl
      simp
    | inr x =>
      simp only [localIndex, Option.some.injEq]
      rintro rfl
      simp
  · rintro rfl
    simp

/-- Order ranks put the four added lines immediately after the old root. -/
def rank (a : Fin n) : Line n → ℕ
  | .inl r => 5 * r.val
  | .inr r => 5 * a.val + r.val.val

@[simp] theorem rank_place (a : Fin n) (i : Fin 5) : rank a (place a i) = 5 * a.val + i.val := by
  by_cases h : i = 0 <;> simp [place, h, rank]

theorem rank_injective (a : Fin n) : Function.Injective (rank a) := by
  rintro (x | x) (y | y) h
  · simp only [Sum.inl.injEq]
    apply Fin.ext
    dsimp [rank] at h
    omega
  · have hy := y.prop
    have hy' : y.val.val ≠ 0 := fun e => hy (Fin.ext e)
    dsimp [rank] at h
    omega
  · have hx := x.prop
    have hx' : x.val.val ≠ 0 := fun e => hx (Fin.ext e)
    dsimp [rank] at h
    omega
  · simp only [Sum.inr.injEq]
    apply Subtype.ext
    apply Fin.ext
    dsimp [rank] at h
    omega

def expanded (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool) :
    Line n → Line n → Prop
  | .inl r, .inl c => A r c ∧ ¬ (r = a ∧ c = b)
  | .inl r, .inr c => r = a ∧ localBoard minus 0 c
  | .inr r, .inl c => c = b ∧ localBoard minus r 0
  | .inr r, .inr c => localBoard minus r c

instance (A : Fin n → Fin n → Prop) [DecidableRel A] (a b : Fin n) (m : Bool)
    (r c : Line n) : Decidable (expanded A a b m r c) := by
  cases r <;> cases c <;> unfold expanded <;> infer_instance

@[simp] theorem expanded_local (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool)
    (r c : Fin 5) :
    expanded A a b minus (place a r) (place b c) ↔ localBoard minus r c := by
  by_cases hr : r = 0 <;> by_cases hc : c = 0 <;>
    simp [place, hr, hc, expanded, no_original_edge]

theorem expanded_external_row (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool)
    (r : Fin n) (hr : r ≠ a) (y : Line n) :
    expanded A a b minus (.inl r) y ↔ ∃ c, y = .inl c ∧ A r c := by
  cases y <;> simp [expanded, hr]

theorem expanded_external_col (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool)
    (c : Fin n) (hc : c ≠ b) (x : Line n) :
    expanded A a b minus x (.inl c) ↔ ∃ r, x = .inl r ∧ A r c := by
  cases x <;> simp [expanded, hc]

theorem expanded_shadow_row (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool)
    (r : Shadow) (y : Line n) :
    expanded A a b minus (.inr r) y ↔ ∃ c, y = place b c ∧ localBoard minus r c := by
  constructor
  · cases y with
    | inl c =>
      rintro ⟨rfl, h⟩
      exact ⟨0, by simp, h⟩
    | inr c =>
      intro h
      exact ⟨c, by simp, h⟩
  · rintro ⟨c, rfl, h⟩
    rw [← place_shadow a r, expanded_local]
    exact h

theorem expanded_shadow_col (A : Fin n → Fin n → Prop) (a b : Fin n) (minus : Bool)
    (c : Shadow) (x : Line n) :
    expanded A a b minus x (.inr c) ↔ ∃ r, x = place a r ∧ localBoard minus r c := by
  constructor
  · cases x with
    | inl r =>
      rintro ⟨rfl, h⟩
      exact ⟨0, by simp, h⟩
    | inr r =>
      intro h
      exact ⟨r, by simp, h⟩
  · rintro ⟨r, rfl, h⟩
    rw [← place_shadow b c, expanded_local]
    exact h

end QLineSwap

namespace QLineSwap
open Finset
variable {n : ℕ}

abbrev Degree {α β : Type*} [Fintype α] [Fintype β]
    (A : α → β → Prop) [DecidableRel A] (d : ℕ) : Prop :=
  (∀ r, (univ.filter (A r)).card ≤ d) ∧
  (∀ c, (univ.filter fun r => A r c).card ≤ d)

private theorem card_split {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter (P ∘ Sum.inl)).card + (univ.filter (P ∘ Sum.inr)).card := by
  classical
  have e : univ.filter P =
      ((univ : Finset α).filter (P ∘ Sum.inl)).disjSum
        ((univ : Finset β).filter (P ∘ Sum.inr)) := by
    ext x; cases x <;> simp
  rw [e, card_disjSum]

private theorem card_port (P : Fin 5 → Prop) [DecidablePred P] :
    ((univ : Finset Shadow).filter fun x : Shadow => P x.val).card ≤
       ((univ : Finset (Fin 5)).filter P).card := by
  classical
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  simpa using hj

private theorem card_shadow_line (P : Line n → Prop) [DecidablePred P]
    (Q : Fin 5 → Prop) [DecidablePred Q] (a : Fin n)
    (h : ∀ x, P x ↔ ∃ i, x = place a i ∧ Q i) :
    (univ.filter P).card = (univ.filter Q).card := by
  classical
  let f : Fin 5 ↪ Line n := ⟨place a, place_injective a⟩
  have e : univ.filter P = (univ.filter Q).map f := by
    ext x
    simp [h, f, and_comm, eq_comm]
  rw [e, card_map]

theorem expanded_degree (A : Fin n → Fin n → Prop) [DecidableRel A]
    (a b : Fin n) (m : Bool) (edge : A a b) (h : Degree A 3) :
    Degree (expanded A a b m) 3 := by
  classical
  constructor
  · intro r
    cases r with
    | inl r =>
      rw [card_split]
      by_cases e : r = a
      · subst r
        have old : (univ.filter ((expanded A a b m (Sum.inl a)) ∘ Sum.inl)) =
            (univ.filter (A a)).erase b := by
          ext c; simp [expanded, and_comm]
        rw [old, card_erase_of_mem (by simpa using edge)]
        have hnew := (card_port (localBoard m 0)).trans ((local_degree m).1 0)
        have hold := h.1 a
        have hp : 0 < (univ.filter (A a)).card := card_pos.mpr ⟨b, by simpa using edge⟩
        have new : (univ.filter ((expanded A a b m (Sum.inl a)) ∘ Sum.inr)) =
            (univ.filter fun r : Shadow => localBoard m 0 r.val) := by
          ext r; simp [expanded]
        rw [new]
        simp at hnew
        omega
      · have ol : (univ.filter (expanded A a b m (.inl r) ∘ Sum.inl)) =
            (univ.filter (A r)) := by
          ext c; simp [expanded, e]
        have nl : (univ.filter (expanded A a b m (.inl r) ∘ Sum.inr)) = ∅ := by
          ext c; simp [expanded, e]
        rw [ol, nl]
        simpa using h.1 r
    | inr r =>
      rw [card_shadow_line _ _ b (expanded_shadow_row A a b m r)]
      simpa [r.property] using (local_degree m).1 r.val
  · intro c
    cases c with
    | inl c =>
      rw [card_split]
      by_cases e : c = b
      · subst c
        have old : (univ.filter ((fun r => expanded A a b m r (Sum.inl b)) ∘ Sum.inl)) =
            (univ.filter fun r => A r b).erase a := by
          ext r; simp [expanded, and_comm]
        rw [old, card_erase_of_mem (by simpa using edge)]
        have hnew := (card_port (fun r => localBoard m r 0)).trans ((local_degree m).2 0)
        have hold := h.2 b
        have hp : 0 < (univ.filter fun r => A r b).card :=
          card_pos.mpr ⟨a, by simpa using edge⟩
        have new : (univ.filter ((fun r => expanded A a b m r (Sum.inl b)) ∘ Sum.inr)) =
            (univ.filter fun r : Shadow => localBoard m r.val 0) := by
          ext r; simp [expanded]
        rw [new]
        simp at hnew
        omega
      · simpa [Function.comp_apply, expanded, e] using h.2 c
    | inr c =>
      rw [card_shadow_line _ _ a (expanded_shadow_col A a b m c)]
      simpa [c.property] using (local_degree m).2 c.val

end QLineSwap
