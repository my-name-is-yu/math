import Sieve

/-! Canonical consecutive tail/head pairing, including odd orders. -/
namespace B5.Hamiltonicity
open Matrix
open scoped BigOperators
noncomputable section

abbrev pairs (k : ℕ) := (k+2)/2
abbrev extra (k : ℕ) := (k+2)%2

def layout (k : ℕ) : Sieve.Layout (k+1) (pairs k) (extra k) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by unfold pairs extra; omega)))

def root (k : ℕ) : Sieve.V (k+1) :=
  layout k (head (⟨0, by unfold pairs; omega⟩ : Fin (pairs k)))

theorem root_ok (k : ℕ) (i : Fin (pairs k)) : layout k (tail i) ≠ root k := by
  intro h
  have h' := (layout k).injective h
  cases h'

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {k : ℕ}

def score (A : Matrix (Fin (k+2)) (Fin (k+2)) K) (samples : Finset K) :=
  Sieve.evaluate A (root k) (layout k) samples

theorem score_eq_weightedHC (A : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (samples : Finset K) (hs : 2*pairs k+1 ≤ samples.card) :
    score A samples = Laplacian.weightedHC A (root k) :=
  Sieve.evaluate_correct A _ _ (root_ok k) samples hs

theorem points_per_sample (k : ℕ) :
    Nat.card {z : Pruning.Cube (k+2) // Pruning.Allowed _ (Matched.pairedLayout (layout k) z)} =
      3^((k+2)/2) * 2^((k+2)%2) := by
  rw [Matched.original_paired_card]
  unfold pairs
  congr 2
  omega

/-- The numerical base of the evaluation count, without asymptotic notation.
For odd orders the factor 4/3 in the squared bound is attained. -/
theorem squared_count_bound (N : ℕ) :
    3 * (3^(N/2) * 2^(N%2))^2 ≤ 4 * 3^N := by
  have hp : 3^N = (3^(N/2))^2 * 3^(N%2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hp, mul_pow]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h] <;> omega

omit [Field K] [CharP K 2] [DecidableEq K] in
/-- Number of numeric cofactor summands across all good interpolation samples.
The additional minor tests and interpolation are outside this count. -/
theorem total_cofactors_le (k : ℕ) (samples : Finset K) (good : Finset K)
    (sub : good ⊆ samples) (size : samples.card = 2*pairs k+1) :
    Fintype.card (good × Ternary.Domain (pairs k) (extra k)) ≤
      (2*pairs k+1) * (3^(pairs k) * 2^(extra k)) := by
  have h := Finset.card_le_card sub
  rw [size] at h
  simpa [Ternary.Domain, Fintype.card_prod, Fintype.card_pi] using
    (Nat.mul_le_mul_right (3^(pairs k) * 2^(extra k)) h)

variable (E : Fin (k+2) → Fin (k+2) → Prop) [DecidableRel E]
/-- Probability is interpreted with a nonempty uniform sampling set S.
The fixed samples used for interpolation are independent of that randomness. -/
theorem false_negative_fraction (succ : Fin (k+2) → Fin (k+2))
    (yes : Decision.Supported E (root k) succ) (samples S : Finset K)
    (hs : 2*pairs k+1 ≤ samples.card) (_hn : S.Nonempty) :
    ((Finset.filter (fun f =>
       score (fun i j => if E i j then f (Fintype.equivFin (Fin (k+2) × Fin (k+2)) (i,j)) else 0)
        samples = 0)
       (Fintype.piFinset (fun _ : Fin (Fintype.card (Fin (k+2) × Fin (k+2))) => S))).card : ℚ≥0) /
      (S.card : ℚ≥0)^Fintype.card (Fin (k+2) × Fin (k+2)) ≤ ((k+2 : ℕ) : ℚ≥0)/S.card := by
  let W (f : Fin (Fintype.card (Fin (k+2) × Fin (k+2))) → K) :
      Matrix (Fin (k+2)) (Fin (k+2)) K :=
    fun i j => if E i j then f (Fintype.equivFin _ (i,j)) else 0
  let assignments := Fintype.piFinset (fun _ : Fin (Fintype.card (Fin (k+2) × Fin (k+2))) => S)
  have eq : assignments.filter (fun f => score (W f) samples = 0) =
      assignments.filter (fun f => Laplacian.weightedHC (W f) (root k) = 0) := by
    apply Finset.filter_congr
    intro f _
    rw [score_eq_weightedHC (W f) samples hs]
  change ((assignments.filter (fun f => score (W f) samples = 0)).card : ℚ≥0) / _ ≤ _
  rw [eq]
  simpa using Decision.weightedHC_bad_fraction E (root k) succ yes S

theorem no_false_positive (no : ¬ ∃ s, Decision.Supported E (root k) s)
    (A : Matrix (Fin (k+2)) (Fin (k+2)) K) (absent : ∀ i j, ¬ E i j → A i j = 0)
    (samples : Finset K) (hs : 2*pairs k+1 ≤ samples.card) : score A samples = 0 := by
  rw [score_eq_weightedHC A samples hs]
  exact Decision.no_hamilton_zero E (root k) no A absent

/-- A one-shot miss probability at most 1/4 for a sampling alphabet of size at least 4N. -/
theorem false_negative_quarter (succ : Fin (k+2) → Fin (k+2))
    (yes : Decision.Supported E (root k) succ) (samples S : Finset K)
    (hs : 2*pairs k+1 ≤ samples.card) (hq : 4*(k+2) ≤ S.card) :
    ((Finset.filter (fun f =>
       score (fun i j => if E i j then f (Fintype.equivFin (Fin (k+2) × Fin (k+2)) (i,j)) else 0)
        samples = 0)
       (Fintype.piFinset (fun _ : Fin (Fintype.card (Fin (k+2) × Fin (k+2))) => S))).card : ℚ≥0) /
      (S.card : ℚ≥0)^Fintype.card (Fin (k+2) × Fin (k+2)) ≤ 1/4 := by
  have hpos : 0 < S.card := by omega
  apply (false_negative_fraction E succ yes samples S hs (Finset.card_pos.mp hpos)).trans
  have hq' : 4 * ((k+2 : ℕ) : ℚ≥0) ≤ (S.card : ℚ≥0) := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)]
  simpa [mul_comm] using hq'

#print axioms false_negative_quarter
#print axioms score_eq_weightedHC
#print axioms points_per_sample
#print axioms squared_count_bound
#print axioms total_cofactors_le
#print axioms false_negative_fraction
#print axioms no_false_positive
end
end B5.Hamiltonicity
