import MarkedRestriction
import Correctness

/-! The eight marked NIST terms are restricted to output coordinates 3,4,5,6.
Their seven left slices live in the space of 7-by-4 matrices. -/
namespace RankExchange.ResidualSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def slots : List Nat := [5,6,7,8,10,11,15,18]
def windowSlices : List Nat := (List.range 7).map fun i =>
  slots.foldl (fun h n => h ^^^ (List.range 28).foldl (fun p j =>
    if PolyMul.nist7SlotCoefficient n i (j/4) (3+j%4) then p + 2^j else p) 0) 0

private def basis := [68081607,209457516,67636247,213692445,201902286,12628080,67945668]
private theorem data_checked : windowSlices = basis := by decide

private def sums : List Nat → List Nat
  | [] => [0]
  | a :: t => let s := sums t; s ++ s.map (a ^^^ ·)

private theorem mem_sums {gs : List Nat} {x : Nat} (h : Spans gs x) : x ∈ sums gs := by
  induction gs generalizing x with
  | nil => change x = 0 at h; simp [sums, h]
  | cons g gs ih =>
    rcases h with h | h
    · exact List.mem_append_left _ (ih h)
    · apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨g ^^^ x, ih h, by simp [← Nat.xor_assoc]⟩

private theorem zero_mem (gs : List Nat) : Spans gs 0 := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

private theorem generator {gs : List Nat} {x : Nat} (hx : x ∈ gs) : Spans gs x := by
  induction gs with
  | nil => simp at hx
  | cons a gs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact Or.inr (by rw [Nat.xor_self]; exact zero_mem gs)
    · exact Or.inl (ih h)

def Simple (p : Nat) := ∃ u v : Nat → Bool, ∀ (i : Fin 7) (j : Fin 4),
  p.testBit (i.val*4+j.val) = (u i.val && v j.val)

private def minor (p : Nat) (i j : Fin 7) (a b : Fin 4) : Bool :=
  (p.testBit (i.val*4+a.val) && p.testBit (j.val*4+b.val)) ==
  (p.testBit (i.val*4+b.val) && p.testBit (j.val*4+a.val))

private theorem simple_minor {p} (h : Simple p) (i j : Fin 7) (a b : Fin 4) :
    minor p i j a b = true := by
  obtain ⟨u,v,h⟩ := h
  simp only [minor, h, beq_iff_eq]
  ac_rfl

private def test (p : Nat) : Bool := !(p.testBit 2 &&
  minor p 0 1 0 2 && minor p 0 4 2 3 && minor p 0 1 1 3)

private theorem finite_minors : (sums basis.reverse).all test = true := by decide

/-- No seven rank-one product matrices span the projected slices of this fixed residual. -/
theorem no_seven (gs : List Nat) (budget : gs.length ≤ 7) (rank_one : ∀ p ∈ gs, Simple p) :
    ¬ (∀ h ∈ windowSlices, Spans gs h) := by
  rw [data_checked]
  intro covers
  have fresh : IndependentOver [] basis := by
    simp only [basis, IndependentOver]; decide
  obtain ⟨rest, len, _, equiv⟩ := exchange_many basis gs [] (by simpa using covers) fresh
  have blen : basis.length = 7 := by decide
  rw [blen] at len
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  simp only [empty, List.nil_append, List.append_nil] at equiv
  have killed : ∀ p ∈ gs, p.testBit 2 = false := by
    intro p hp
    have inside := mem_sums ((equiv p).mp (generator hp))
    have ok := List.all_eq_true.mp finite_minors p inside
    have shape := simple_minor (rank_one p hp)
    simpa [test, shape] using ok
  have z := MarkedRestriction.separator (fun p => p.testBit 2) (by decide)
    (fun x y => Nat.testBit_xor x y 2) killed (covers 68081607 (by decide))
  exact (by decide : (68081607 : Nat).testBit 2 ≠ false) z

#print axioms no_seven
end RankExchange.ResidualSeven
