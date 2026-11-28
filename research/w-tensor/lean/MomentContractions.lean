import LocalMoments

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]

structure WAtoms (K Slot Atom Side : Type*) where
  left : Atom → Slot → Bool → K
  right : Atom → Slot → Bool → K
  hinge : Atom → Slot → Bool → K
  first : Atom → Side → K
  second : Atom → Side → K

variable {S A B : Type*} [Fintype S] [Fintype A] [DecidableEq B]

def scalarIdentity (a b : B) : K := if a = b then 1 else 0

def WAtoms.node (D : WAtoms K S A B) (s : A) (j : S) (i : WBits) : K :=
  localCoordinate (D.left s j) (D.right s j) (D.hinge s j) i

def WAtoms.MomentEquations (D : WAtoms K S A B) : Prop :=
  ∀ a b : B, ∀ c : S → WBits,
    (∑ s, D.first s a * D.second s b * ∏ j, D.node s j (c j)) =
      scalarIdentity a b * ∏ j, wEntry (c j).1 (c j).2.1 (c j).2.2

def WAtoms.pairEval (D : WAtoms K S A B) (s : A) (j : S) (p : WBits → K) : K :=
  ∑ bits, p bits * D.node s j bits

def targetTest (p : WBits → K) : K :=
  ∑ bits, p bits * wEntry bits.1 bits.2.1 bits.2.2

/-- Extends coefficient comparison to products of arbitrary multilinear
    contractions on the individual W blocks. -/
theorem linear_moment (D : WAtoms K S A B) (hD : D.MomentEquations)
    (a b : B) (p : S → WBits → K) :
    (∑ s, D.first s a * D.second s b * ∏ j, D.pairEval s j (p j)) =
      scalarIdentity a b * ∏ j, targetTest (p j) := by
  classical
  simp only [WAtoms.pairEval, targetTest, Fintype.prod_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  have hf :
      (∑ s, D.first s a * D.second s b * ∏ j, p j (c j) * D.node s j (c j)) =
        (∏ j, p j (c j)) *
          ∑ s, D.first s a * D.second s b * ∏ j, D.node s j (c j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.prod_mul_distrib]
    ring
  rw [hf, hD a b c, Finset.prod_mul_distrib]
  ring

#print axioms linear_moment

end WTensor
