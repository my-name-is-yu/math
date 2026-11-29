import Std

/-!
A binary matrix is packed into a natural number, and matrix addition is bitwise XOR.
We prove basis exchange with a fixed generator budget and instantiate it on the
three evaluation products used in the rank certificates. The profile enumerations
are checked by separate programs.
-/
namespace RankExchange

def Spans : List Nat → Nat → Prop
  | [], x => x = 0
  | g :: gs, x => Spans gs x ∨ Spans gs (g ^^^ x)

def decideSpans : (gs : List Nat) → (x : Nat) → Decidable (Spans gs x)
  | [], x => inferInstanceAs (Decidable (x = 0))
  | g :: gs, x =>
    letI := decideSpans gs x
    letI := decideSpans gs (g ^^^ x)
    inferInstanceAs (Decidable (_ ∨ _))

instance (gs : List Nat) (x : Nat) : Decidable (Spans gs x) := decideSpans gs x

private theorem xor_swap (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

private theorem cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem span_zero (gs : List Nat) : Spans gs 0 := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

private theorem span_add {gs : List Nat} {x y : Nat} (hx : Spans gs x)
    (hy : Spans gs y) : Spans gs (x ^^^ y) := by
  induction gs generalizing x y with
  | nil =>
    change x = 0 at hx
    change y = 0 at hy
    simp [Spans, hx, hy]
  | cons g gs ih =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (ih hx hy)
    · exact Or.inr (by rw [xor_swap]; exact ih hx hy)
    · exact Or.inr (by rw [← Nat.xor_assoc]; exact ih hx hy)
    · have h := ih hx hy
      have e : (g ^^^ x) ^^^ (g ^^^ y) = x ^^^ y := by
        rw [Nat.xor_assoc, xor_swap x g, cancel]
      exact Or.inl (e ▸ h)

private theorem insert_after (pre tail : List Nat) (a x : Nat) :
    Spans (pre ++ a :: tail) x ↔ Spans (a :: (pre ++ tail)) x := by
  induction pre generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (Spans (gs ++ a :: tail) x ∨ Spans (gs ++ a :: tail) (g ^^^ x)) ↔ _
    rw [ih, ih]
    change ((Spans (gs ++ tail) x ∨ Spans (gs ++ tail) (a ^^^ x)) ∨
      Spans (gs ++ tail) (g ^^^ x) ∨ Spans (gs ++ tail) (a ^^^ (g ^^^ x))) ↔
      (Spans (gs ++ tail) x ∨ Spans (gs ++ tail) (g ^^^ x)) ∨
      Spans (gs ++ tail) (a ^^^ x) ∨ Spans (gs ++ tail) (g ^^^ (a ^^^ x))
    rw [xor_swap a g]
    simp only [or_assoc, or_left_comm, or_comm]

/-- Insert a marked product without changing the span, replacing one free generator. -/
theorem exchange {keep free : List Nat} {x : Nat} (old : Spans (free ++ keep) x)
    (fresh : ¬ Spans keep x) :
    ∃ rest : List Nat, rest.length + 1 = free.length ∧
      (∀ y ∈ rest, y ∈ free) ∧
      ∀ z, Spans (free ++ keep) z ↔ Spans (rest ++ x :: keep) z := by
  induction free with
  | nil => exact False.elim (fresh old)
  | cons g gs ih =>
    by_cases h : Spans (gs ++ keep) x
    · obtain ⟨rs, len, sub, eqv⟩ := ih h
      refine ⟨g :: rs, by simp [len], ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with he | hm
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (sub y hm))
      · intro z
        exact or_congr (eqv z) (eqv (g ^^^ z))
    · have both : Spans (gs ++ keep) (g ^^^ x) := old.resolve_left h
      refine ⟨gs, rfl, fun y hy => List.mem_cons.mpr (Or.inr hy), ?_⟩
      intro z
      rw [insert_after]
      change (_ ∨ Spans (gs ++ keep) (g ^^^ z)) ↔ (_ ∨ Spans (gs ++ keep) (x ^^^ z))
      apply or_congr Iff.rfl
      constructor
      · intro hz
        have eqn : (g ^^^ x) ^^^ (g ^^^ z) = x ^^^ z := by
          rw [Nat.xor_assoc, xor_swap x g, cancel]
        exact eqn ▸ span_add both hz
      · intro hz
        have eqn : (g ^^^ x) ^^^ (x ^^^ z) = g ^^^ z := by
          rw [Nat.xor_assoc, cancel]
        exact eqn ▸ span_add both hz

def IndependentOver : List Nat → List Nat → Prop
  | _, [] => True
  | keep, x :: xs => ¬ Spans keep x ∧ IndependentOver (x :: keep) xs

/-- All independent designated products can be included simultaneously. -/
theorem exchange_many (targets free keep : List Nat)
    (present : ∀ x ∈ targets, Spans (free ++ keep) x)
    (fresh : IndependentOver keep targets) :
    ∃ rest : List Nat, rest.length + targets.length = free.length ∧
      (∀ y ∈ rest, y ∈ free) ∧
      ∀ z, Spans (free ++ keep) z ↔ Spans (rest ++ (targets.reverse ++ keep)) z := by
  induction targets generalizing free keep with
  | nil => exact ⟨free, by simp, fun _ h => h, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨mid, len, sub, eqv⟩ := exchange (present x (by simp)) fresh.1
    have available : ∀ y ∈ xs, Spans (mid ++ x :: keep) y :=
      fun y hy => (eqv y).mp (present y (List.mem_cons.mpr (Or.inr hy)))
    obtain ⟨rs, len', sub', eqv'⟩ := ih mid (x :: keep) available fresh.2
    refine ⟨rs, by simp only [List.length_cons]; omega, fun y hy => sub y (sub' y hy), ?_⟩
    intro z
    simpa [List.reverse_cons, List.append_assoc] using (eqv z).trans (eqv' z)



def slices (n m : Nat) : List Nat :=
  (List.range (n+m-1)).map fun degree =>
    (List.range (n*m)).foldl (fun word pos =>
      if pos / m + pos % m = degree then word + 2^pos else word) 0

def anchors (n m : Nat) : List Nat :=
  [1, 2^(n*m-1), 2^(n*m)-1]

private theorem span_sum (gs terms : List Nat) (h : ∀ p ∈ terms, Spans gs p) :
    Spans gs (terms.foldr (· ^^^ ·) 0) := by
  induction terms with
  | nil => exact span_zero gs
  | cons a as ih =>
    exact span_add (h a (by simp)) (ih fun p hp => h p (List.mem_cons.mpr (Or.inr hp)))

def Normalization (n m : Nat) : Prop :=
  ∀ (products : List Nat), (∀ p ∈ slices n m, Spans products p) →
    ∃ rest : List Nat, rest.length + 3 = products.length ∧
      (∀ y ∈ rest, y ∈ products) ∧
      ∀ z, Spans products z ↔ Spans (rest ++ (anchors n m).reverse) z

private theorem from_slices (n m : Nat) (constant : 1 ∈ slices n m)
    (leading : 2^(n*m-1) ∈ slices n m)
    (atOne : (slices n m).foldr (· ^^^ ·) 0 = 2^(n*m)-1)
    (independent : IndependentOver [] (anchors n m)) : Normalization n m := by
  intro products covers
  have atAnchors : ∀ x ∈ anchors n m, Spans (products ++ []) x := by
    intro x hx
    simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [List.append_nil]
    rcases hx with h | h | h
    · exact h ▸ covers 1 constant
    · exact h ▸ covers _ leading
    · exact h ▸ atOne ▸ span_sum products (slices n m) covers
  simpa [anchors] using exchange_many (anchors n m) products [] atAnchors independent

-- At zero and infinity the evaluation matrices are unit bits. At one
-- the matrix is the XOR of every convolution slice, with every entry set.
theorem six_normalize : Normalization 6 6 :=
  from_slices 6 6 (by decide) (by decide) (by decide) (by
    simp only [anchors, IndependentOver, Spans]; decide)

theorem rectangular_normalize : Normalization 6 7 :=
  from_slices 6 7 (by decide) (by decide) (by decide) (by
    simp only [anchors, IndependentOver, Spans]; decide)

theorem seven_normalize : Normalization 7 7 :=
  from_slices 7 7 (by decide) (by decide) (by decide) (by
    simp only [anchors, IndependentOver, Spans]; decide)

theorem eight_normalize : Normalization 8 8 :=
  from_slices 8 8 (by decide) (by decide) (by decide) (by
    simp only [anchors, IndependentOver, Spans]; decide)

#print axioms exchange_many
#print axioms six_normalize
#print axioms rectangular_normalize
#print axioms seven_normalize
#print axioms eight_normalize

end RankExchange
