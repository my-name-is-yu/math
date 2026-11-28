import OrdinaryRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]

abbrev LocalTest := Option Bool
abbrev WBits := Bool × Bool × Bool

def localCoordinate (x y z : Bool → K) (i : WBits) :=
  x i.1 * y i.2.1 * z i.2.2

def weightPoly (u : K) (l r : LocalTest) (i : WBits) : K :=
  (if i.1 = l.getD true ∧ i.2.1 = r.getD true then
    if i.2.2 then 1 else u
   else 0) -
  (if l = none ∧ i.1 = false ∧ i.2.1 = r.getD true ∧ i.2.2 = true then u else 0) -
  (if r = none ∧ i.1 = l.getD true ∧ i.2.1 = false ∧ i.2.2 = true then u else 0)

def hingeWeight (u : K) (z : Bool → K) : K := u * z false + z true

def testedVector (u : K) (z x : Bool → K) (l : LocalTest) : K :=
  match l with
  | some i => x i
  | none => x true - (u * z true / hingeWeight u z) * x false

def poleTerm (u : K) (x y z : Bool → K) : K :=
  u ^ 2 * (z true ^ 2 / hingeWeight u z) * x false * y false

/-- Expanding the left and right tests involves only multilinear terms,
    except for the shared extra-extra pole. -/
theorem atom_pair_expansion (u : K) (x y z : Bool → K) (l r : LocalTest)
    (h : hingeWeight u z ≠ 0) :
    hingeWeight u z * testedVector u z x l * testedVector u z y r =
      (∑ i : WBits, weightPoly u l r i * localCoordinate x y z i) +
        (if l = none ∧ r = none then poleTerm u x y z else 0) := by
  have hu : u * z false + z true ≠ 0 := h
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, weightPoly, localCoordinate,
      testedVector, hingeWeight, poleTerm] <;> (try field_simp [hu]) <;> ring

def localBasic (u : K) (l r : Bool) : K :=
  match l, r with
  | false, false => 1
  | true, false | false, true => u
  | true, true => 0

/-- The multilinear part of a pairing with an extra test vanishes on W. -/
theorem W_pair_moment (u : K) (l r : LocalTest) :
    (∑ i : WBits, weightPoly u l r i * wEntry i.1 i.2.1 i.2.2) =
      match l, r with
      | some a, some b => localBasic u a b
      | _, _ => 0 := by
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, weightPoly, wEntry, localBasic]


theorem atom_basic_moment (u : K) (x y z : Bool → K) (l r : Bool) :
    (∑ i : WBits, weightPoly u (some l) (some r) i * localCoordinate x y z i) =
      (hingeWeight u z) * x l * y r := by
  cases l <;> cases r <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, weightPoly, localCoordinate, hingeWeight] <;> ring

#print axioms atom_pair_expansion
#print axioms W_pair_moment

end WTensor
