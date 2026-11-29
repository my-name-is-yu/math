import RankExchange

/-! Restrict the left polynomial to multiples of x and the right polynomial
to degree at most six. This projects an eight-by-eight coefficient matrix
onto seven rows and seven columns. -/
namespace RankExchange

private def extract : List Nat → Nat → Nat
  | [], _ => 0
  | pos :: tail, x => (x.testBit pos).toNat ^^^ (extract tail x <<< 1)

private theorem extract_zero (indices : List Nat) : extract indices 0 = 0 := by
  induction indices with
  | nil => simp [extract]
  | cons p ps ih => simp [extract, ih]

private theorem extract_add (indices : List Nat) (x y : Nat) :
    extract indices (x ^^^ y) = extract indices x ^^^ extract indices y := by
  induction indices with
  | nil => simp [extract]
  | cons p ps ih =>
    simp only [extract, Nat.testBit_xor, ih, Nat.shiftLeft_xor_distrib]
    have hb : ((x.testBit p) ^^ (y.testBit p)).toNat =
        (x.testBit p).toNat ^^^ (y.testBit p).toNat := by
      cases x.testBit p <;> cases y.testBit p <;> rfl
    rw [hb]
    ac_rfl

private theorem extract_bit (indices : List Nat) {q src : Nat} (x : Nat)
    (h : indices[q]? = some src) : (extract indices x).testBit q = x.testBit src := by
  induction indices generalizing q with
  | nil => simp at h
  | cons p ps ih =>
    cases q with
    | zero =>
      simp at h
      subst src
      cases hb : x.testBit p <;> simp [extract, hb, Nat.testBit_shiftLeft]
    | succ q =>
      simp at h
      have oneBit : Nat.testBit 1 (q+1) = false := by
        rw [Nat.testBit_succ]; simp
      cases hb : x.testBit p <;> simp [extract, hb, Nat.testBit_shiftLeft, ih h, oneBit]

private def slots := (List.range 49).map fun q => (q/7+1)*8 + q%7
private def restrict8 := extract slots

/-- Rank at most one on the indicated bits. Zero products are allowed. -/
def Simple (n : Nat) (p : Nat) : Prop :=
  ∃ u v : Nat → Bool, ∀ i j : Fin n,
    p.testBit (i.val*n+j.val) = (u i.val && v j.val)

private theorem simple_restrict {p : Nat} (hp : Simple 8 p) : Simple 7 (restrict8 p) := by
  obtain ⟨u, v, coord⟩ := hp
  refine ⟨fun i => u (i+1), v, ?_⟩
  have positions : ∀ i j : Fin 7, slots[i.val*7+j.val]? = some ((i.val+1)*8+j.val) := by decide
  intro i j
  exact (extract_bit slots p (positions i j)).trans
    (coord ⟨i.val+1, by omega⟩ ⟨j.val, by omega⟩)

private theorem map_span (gs : List Nat) (x : Nat) (h : Spans gs x) :
    Spans (gs.map restrict8) (restrict8 x) := by
  induction gs generalizing x with
  | nil =>
    change x = 0 at h
    exact h ▸ extract_zero slots
  | cons g gs ih =>
    rcases h with h | h
    · exact Or.inl (ih _ h)
    · exact Or.inr (extract_add slots g x ▸ ih _ h)

private theorem append_zeros (gs : List Nat) (x : Nat) :
    Spans (gs ++ [0,0]) x ↔ Spans gs x := by
  induction gs generalizing x with
  | nil => simp [Spans]
  | cons g gs ih => exact or_congr (ih x) (ih (g ^^^ x))

/-- A bilinear product-span scheme of at most r products for full convolution. -/
def HasScheme (n r : Nat) : Prop :=
  ∃ gs : List Nat, gs.length ≤ r ∧ (∀ p ∈ gs, Simple n p) ∧
    ∀ h ∈ slices n n, Spans gs h

theorem eight_to_seven (r : Nat) (h : HasScheme 8 (r+2)) : HasScheme 7 r := by
  obtain ⟨gs, limit, simple, covers⟩ := h
  obtain ⟨rest, len, sub, eqv⟩ := eight_normalize gs covers
  let ones := restrict8 (2^(8*8)-1)
  refine ⟨rest.map restrict8 ++ [ones], by simp; omega, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hm | hm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact simple_restrict (simple _ (sub _ ha))
    · simp only [List.mem_singleton] at hm
      subst p
      refine ⟨fun _ => true, fun _ => true, ?_⟩
      decide
  · have image : ∀ h ∈ slices 7 7, h ∈ (slices 8 8).map restrict8 := by decide
    intro h hh
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp (image h hh)
    have lifted := map_span _ _ ((eqv old).mp (covers old hold))
    have dropped : ((anchors 8 8).reverse.map restrict8) = [ones,0,0] := by decide
    rw [List.map_append, dropped] at lifted
    exact (append_zeros (rest.map restrict8 ++ [ones]) _).mp (by simpa using lifted)

/-- The finite seven-term certificate supplies the premise of this implication. -/
theorem eight_excludes_22 (no20 : ¬ HasScheme 7 20) : ¬ HasScheme 8 22 :=
  fun alg => no20 (eight_to_seven 20 alg)

#print axioms eight_to_seven
#print axioms eight_excludes_22

end RankExchange
