module
public import ClauseBound.TopN.Defs
public import StepMachines.Math.Pull
import all StepMachines.Math.Pull
import all ClauseBound.TopN.Arith

namespace WeightedCSP
public theorem root17_spec (v : ℕ) :
    (ClauseBound.TopN.root17 v).length^17 ≤ v ∧ v < ((ClauseBound.TopN.root17 v).length+1)^17 :=
  ClauseBound.TopN.Arith.root17_spec v
/-- The finite reindexing lemma underlying R3's public value_pull. -/
public theorem sum_names {J X : Type*} [Fintype J] [LinearOrder J] (n : J → ℕ)
    {S : J → Finset X} (code : ∀ a, Groundwork.Code (S a) (n a)) (f : (J → X) → ℤ) :
    ∑ z ∈ Fintype.piFinset (fun a => (code a).D), f (fun a => (code a).dec (z a)) =
      ∑ x ∈ Fintype.piFinset S, f x :=
  Groundwork.Network.sum_pi_dec n code f
end WeightedCSP
