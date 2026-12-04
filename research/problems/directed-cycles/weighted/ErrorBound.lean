import Decision
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

open scoped BigOperators
open Finset MvPolynomial

namespace B5.Decision
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
variable (E : V → V → Prop) [DecidableRel E]

theorem hcPolynomial_homogeneous (r : V) :
    (hcPolynomial (R := R) E r).IsHomogeneous (Fintype.card V) := by
  classical
  unfold hcPolynomial B5.Laplacian.weightedHC
  apply (homogeneousSubmodule (V × V) R (Fintype.card V)).sum_mem
  intro s _
  split_ifs
  · have h (i : V) : (if E i (s i) then X (i,s i) else 0 : MvPolynomial (V × V) R).IsHomogeneous 1 := by
      split_ifs
      · exact isHomogeneous_X R (i,s i)
      · exact isHomogeneous_zero _ _ _
    simpa using IsHomogeneous.prod (univ : Finset V) (fun i => if E i (s i) then X (i,s i) else 0) (fun _ => 1) (fun i _ => h i)
  · exact isHomogeneous_zero _ _ _

theorem hcPolynomial_degree (r : V) :
    (hcPolynomial (R := R) E r).totalDegree ≤ Fintype.card V :=
  (hcPolynomial_homogeneous E r).totalDegree_le

/-- Number all ordered vertex pairs; absent arcs remain unused variables. -/
noncomputable def numberedHC (r : V) : MvPolynomial (Fin (Fintype.card (V × V))) R :=
  rename (Fintype.equivFin (V × V)) (hcPolynomial E r)

theorem eval_numberedHC (r : V) (f : Fin (Fintype.card (V × V)) → R) :
    eval f (numberedHC (R := R) E r) =
      B5.Laplacian.weightedHC (fun i j => if E i j then f (Fintype.equivFin (V × V) (i,j)) else 0) r := by
  rw [numberedHC, eval_rename, eval_hcPolynomial]
  rfl

variable [IsDomain R] [DecidableEq R]

theorem hc_bad_fraction (r : V) (s : V → V) (hs : Supported E r s) (S : Finset R) :
    (#{f ∈ Fintype.piFinset (fun _ : Fin (Fintype.card (V × V)) => S) |
       eval f (numberedHC (R := R) E r) = 0} : ℚ≥0) /
      (S.card : ℚ≥0) ^ Fintype.card (V × V) ≤ (Fintype.card V : ℚ≥0) / S.card := by
  classical
  have hp : numberedHC (R := R) E r ≠ 0 := by
    unfold numberedHC
    exact (MvPolynomial.rename_injective _ (Fintype.equivFin (V × V)).injective).ne
      (hamilton_polynomial_ne_zero E r s hs)
  have hd : (numberedHC (R := R) E r).totalDegree ≤ Fintype.card V :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hcPolynomial_degree E r)
  calc
    _ ≤ (numberedHC (R := R) E r).totalDegree / (S.card : ℚ≥0) :=
      MvPolynomial.schwartz_zippel_totalDegree hp S
    _ ≤ _ := by gcongr

theorem weightedHC_bad_fraction (r : V) (s : V → V) (hs : Supported E r s) (S : Finset R) :
    (#{f ∈ Fintype.piFinset (fun _ : Fin (Fintype.card (V × V)) => S) |
       B5.Laplacian.weightedHC (fun i j => if E i j then f (Fintype.equivFin (V × V) (i,j)) else 0) r = 0} : ℚ≥0) /
      (S.card : ℚ≥0) ^ Fintype.card (V × V) ≤ (Fintype.card V : ℚ≥0) / S.card := by
  simpa only [eval_numberedHC] using hc_bad_fraction E r s hs S

end B5.Decision

#print axioms B5.Decision.weightedHC_bad_fraction
