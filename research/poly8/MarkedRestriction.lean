import RankExchange

/-! Project a product span through a binary linear map and count its surviving
slots with multiplicity. The concrete local rank-one pool decisions are
checked separately from this implication. -/
namespace RankExchange.MarkedRestriction

def active (π : Nat → Nat) : List Nat → List Nat
  | [] => []
  | g :: gs => if π g = 0 then active π gs else π g :: active π gs

theorem active_length (π : Nat → Nat) (gs : List Nat) :
    (active π gs).length = (gs.filter (fun g => π g != 0)).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : π g = 0 <;> simp [active, h, ih]

private theorem zero_in_span (gs : List Nat) : Spans gs 0 := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

private theorem generator_in_span {gs : List Nat} {a : Nat} (ha : a ∈ gs) : Spans gs a := by
  induction gs with
  | nil => simp at ha
  | cons g tail ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Or.inr (by rw [Nat.xor_self]; exact zero_in_span tail)
    · exact Or.inl (ih h)

private theorem project_span (π : Nat → Nat) (zero : π 0 = 0)
    (linear : ∀ x y, π (x ^^^ y) = π x ^^^ π y) {gs : List Nat} {x : Nat}
    (hx : Spans gs x) : Spans (active π gs) (π x) := by
  induction gs generalizing x with
  | nil =>
    change x = 0 at hx
    exact hx ▸ zero
  | cons g gs ih =>
    by_cases h : π g = 0
    · simp only [active, h, if_pos]
      rcases hx with hx | hx
      · exact ih hx
      · simpa only [linear, h, Nat.zero_xor] using ih hx
    · simp only [active, if_neg h]
      rcases hx with hx | hx
      · exact Or.inl (ih hx)
      · exact Or.inr (linear g x ▸ ih hx)

private theorem active_allowed (π : Nat → Nat) (pool : Nat → Prop) (gs : List Nat)
    (allowed : ∀ g ∈ gs, π g ≠ 0 → pool (π g)) : ∀ y ∈ active π gs, pool y := by
  induction gs with
  | nil => simp [active]
  | cons g gs ih =>
    have tail := ih (fun p hp => allowed p (List.mem_cons.mpr (Or.inr hp)))
    by_cases h : π g = 0
    · simpa [active, h] using tail
    · intro y hy
      simp only [active, if_neg h, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact allowed g (by simp) h
      · exact tail y hy

def Fits (pool : Nat → Prop) (budget : Nat) (targets : List Nat) : Prop :=
  ∃ ys : List Nat, ys.length ≤ budget ∧ (∀ y ∈ ys, pool y) ∧
    ∀ h ∈ targets, Spans ys h

/-- One active-slot budget must span all restricted slices and any designated product. -/
theorem marked_local_cover (π : Nat → Nat) (zero : π 0 = 0)
    (linear : ∀ x y, π (x ^^^ y) = π x ^^^ π y) (pool : Nat → Prop)
    {gs targets : List Nat} {mark budget : Nat} (occurs : mark ∈ gs)
    (original : ∀ h ∈ targets, Spans gs h)
    (allowed : ∀ g ∈ gs, π g ≠ 0 → pool (π g))
    (count : (gs.filter (fun g => π g != 0)).length ≤ budget) :
    Fits pool budget (π mark :: targets.map π) := by
  refine ⟨active π gs, (active_length π gs) ▸ count, active_allowed π pool gs allowed, ?_⟩
  intro h hh
  rcases List.mem_cons.mp hh with rfl | hh
  · exact project_span π zero linear (generator_in_span occurs)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    exact project_span π zero linear (original x hx)

/-- A binary linear functional vanishing on every possible slot also vanishes on every output. -/
theorem separator (φ : Nat → Bool) (zero : φ 0 = false)
    (linear : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y)) {gs : List Nat}
    (killed : ∀ g ∈ gs, φ g = false) {target : Nat} (covered : Spans gs target) :
    φ target = false := by
  induction gs generalizing target with
  | nil =>
    change target = 0 at covered
    exact covered ▸ zero
  | cons g gs ih =>
    have tail := fun y hy => killed y (List.mem_cons.mpr (Or.inr hy))
    rcases covered with h | h
    · exact ih tail h
    · simpa [linear, killed g (by simp)] using ih tail h

#print axioms active_length
#print axioms marked_local_cover
#print axioms separator

end RankExchange.MarkedRestriction
