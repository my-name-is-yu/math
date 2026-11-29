import FieldProjection

/-! Lower bounds from linear output projections of a physical circuit.
The transfer is independent of the input count, output count, function degree
and circuit size. It does not certify a finite pencil table. -/
namespace EightInputLifts.OutputFlag
open SevenInputLifts.Semantic
open Projection

def Lower (f : I → Fn n) (budget : Nat) : Prop :=
  ∀ ds : List (Fn n), Circuit false ds → (∀ i, Available ds (f i)) → budget ≤ ds.length

private theorem readout {f : I → Fn n} (available : ∀ i, Available ds (f i)) :
    ∀ is : List I, Available ds (output f is) := by
  intro is
  induction is with
  | nil => exact .affine (by intro u x; rfl)
  | cons i is ih => exact .add (available i) ih

/-- A free projection of any set of outputs inherits its ordinary lower bound. -/
theorem project (f : I → Fn n) (rows : J → List I)
    (bound : Lower (fun j => output f (rows j)) budget) : Lower f budget := by
  intro ds built available
  exact bound ds built (fun j => readout available (rows j))

/-- For every possible last readout column, pick any projection that kills
the column. If they all require b gates and the target needs a gate, the
whole target requires b+1. Zero readout columns are allowed. -/
theorem erase_last (f : I → Fn n) (pick : (I → Bool) → J → List I)
    (nonfree : ¬ ∀ i, Available [] (f i))
    (annihilates : ∀ c j, row c (pick c j) = false)
    (bounds : ∀ c, Lower (fun j => output f (pick c j)) budget) : Lower f (budget+1) := by
  intro ds built available
  cases built with
  | empty => exact (nonfree available).elim
  | @step old p q preceding _ _ _ =>
    obtain ⟨c,hc⟩ := cancel_last f available
    have lower := bounds c old preceding (fun j => hc (pick c j) (annihilates c j))
    simpa using Nat.succ_le_succ lower

/-- Combine a single strong projection with the family of all last columns. -/
theorem flag_bound (f : I → Fn n) (rows : K → List I) (pick : (I → Bool) → J → List I)
    (nonfree : ¬ ∀ i, Available [] (f i))
    (annihilates : ∀ c j, row c (pick c j) = false)
    (one : Lower (fun j => output f (rows j)) upperChild)
    (each : ∀ c, Lower (fun j => output f (pick c j)) lowerChild) :
    Lower f (max upperChild (lowerChild+1)) := by
  intro ds built available
  exact Nat.max_le.mpr ⟨project f rows one ds built available,
    erase_last f pick nonfree annihilates each ds built available⟩

#print axioms project
#print axioms erase_last
#print axioms flag_bound
end EightInputLifts.OutputFlag
