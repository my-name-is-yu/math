import Ternary
import Padding
import ErrorBound

/-! The scalar computed by interpolation, for every input adjacency matrix. -/
namespace B5.Sieve
open Matrix MvPolynomial
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {n m d : ℕ}
abbrev V (n : ℕ) := Fin (n+1)
abbrev Layout (n m d : ℕ) := Packed (Fin m) (Fin d) ≃ V n

def src (p : Layout n m d) : Fin m ↪ V n :=
  ⟨fun i => p (tail i), fun _ _ h => by simpa [tail] using p.injective h⟩
def dst (p : Layout n m d) : Fin m ↪ V n :=
  ⟨fun i => p (head i), fun _ _ h => by simpa [head] using p.injective h⟩

def evaluate (A : Matrix (V n) (V n) K) (r : V n) (p : Layout n m d) (samples : Finset K) : K :=
  let B := Matrix.of (Padding.perturb A (src p) (dst p))
  let atT := fun t => B.map (Polynomial.evalRingHom t)
  let good := samples.filter fun t => (Matched.crossingMinor (atT t) p).det ≠ 0
  (Lagrange.interpolate good id (fun t => Ternary.sample (atT t) r p)).eval 0

/-- Fixed-weight recovery with no nonsingularity assumption on the input. -/
theorem evaluate_correct (A : Matrix (V n) (V n) K) (r : V n) (p : Layout n m d)
    (hr : ∀ i, p (tail i) ≠ r) (samples : Finset K) (hs : 2*m+1 ≤ samples.card) :
    evaluate A r p samples = Laplacian.weightedHC A r := by
  classical
  let B := Matrix.of (Padding.perturb A (src p) (dst p))
  let atT := fun t : K => B.map (Polynomial.evalRingHom t)
  let good := samples.filter fun t => (Matched.crossingMinor (atT t) p).det ≠ 0
  have hpad := (Padding.fixed_weight_recovery A r (src p) (dst p) samples (by simpa using hs)).2
  change Laplacian.weightedHC A r =
    (Lagrange.interpolate good id (fun t => Laplacian.weightedHC (atT t) r)).eval 0 at hpad
  rw [hpad]
  unfold evaluate
  apply congrArg (Polynomial.eval 0)
  apply Lagrange.interpolate_eq_of_values_eq_on
  intro t ht
  exact Ternary.sample_eq_weightedHC (atT t) r p (Finset.mem_filter.mp ht).2 hr

#print axioms evaluate_correct
end
end B5.Sieve
