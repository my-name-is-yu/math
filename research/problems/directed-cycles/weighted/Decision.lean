import Laplacian

open scoped BigOperators
open Matrix MvPolynomial Finset

namespace B5.Decision
open B5.Laplacian

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- A directed graph admits the successor map as a Hamilton cycle. -/
def Supported (E : V → V → Prop) (r : V) (s : V → V) : Prop :=
  Function.Bijective s ∧ Rooted r s ∧ ∀ i, E i (s i)

/-- Weight precisely the edges used by one prescribed successor map. -/
def witnessMatrix (s : V → V) : Matrix V V R :=
  fun i j => if j = s i then 1 else 0

theorem witness_weightedHC (r : V) (s : V → V)
    (hs : Function.Bijective s ∧ Rooted r s) :
    weightedHC (witnessMatrix (R := R) s) r = 1 := by
  classical
  unfold weightedHC
  rw [Finset.sum_eq_single s]
  · rw [if_pos hs]
    simp [witnessMatrix]
  · intro t _ hne
    by_cases ht : Function.Bijective t ∧ Rooted r t
    · rw [if_pos ht]
      have hdiff : ∃ i, t i ≠ s i := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨i, hi⟩ := hdiff
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [witnessMatrix, hi]
    · rw [if_neg ht]
  · simp

variable (E : V → V → Prop) [DecidableRel E]

/-- Each present arc gets its own independent variable; absent arcs are zero. -/
noncomputable def hcPolynomial (r : V) : MvPolynomial (V × V) R :=
  weightedHC (fun i j => if E i j then X (i,j) else 0) r

theorem eval_hcPolynomial (r : V) (w : V × V → R) :
    eval w (hcPolynomial (R := R) E r) =
      weightedHC (fun i j => if E i j then w (i,j) else 0) r := by
  classical
  simp only [hcPolynomial, weightedHC, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp
  · simp

theorem no_hamilton_zero (r : V) (h : ¬ ∃ s, Supported E r s)
    (A : Matrix V V R) (hA : ∀ i j, ¬ E i j → A i j = 0) :
    weightedHC A r = 0 := by
  classical
  unfold weightedHC
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : Function.Bijective s ∧ Rooted r s
  · rw [if_pos hs]
    have missing : ∃ i, ¬ E i (s i) := by
      by_contra hn
      push Not at hn
      exact h ⟨s, hs.1, hs.2, hn⟩
    obtain ⟨i, hi⟩ := missing
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hA i (s i) hi)
  · rw [if_neg hs]

theorem no_hamilton_polynomial_zero (r : V) (h : ¬ ∃ s, Supported E r s) :
    hcPolynomial (R := R) E r = 0 := by
  apply no_hamilton_zero E r h
  intro i j hij
  simp [hij]

theorem hamilton_polynomial_ne_zero [Nontrivial R] (r : V) (s : V → V)
    (hs : Supported E r s) : hcPolynomial (R := R) E r ≠ 0 := by
  classical
  let w : V × V → R := fun ij => witnessMatrix s ij.1 ij.2
  have hw : (fun i j => if E i j then w (i,j) else 0) = witnessMatrix s := by
    funext i j
    by_cases hij : j = s i
    · subst j
      simp [w, witnessMatrix, hs.2.2 i]
    · simp [w, witnessMatrix, hij]
  intro h
  have he := eval_hcPolynomial E r w
  rw [h, map_zero, hw, witness_weightedHC r s ⟨hs.1,hs.2.1⟩] at he
  exact zero_ne_one he

end B5.Decision

#print axioms B5.Decision.hamilton_polynomial_ne_zero
#print axioms B5.Decision.no_hamilton_polynomial_zero
