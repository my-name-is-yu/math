import FieldExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]

/-- Two flag slots, three pairs of individual slots, and the three cubic slots. -/
abbrev OcticCubicSlot := Bool ⊕ ((Fin 3 × Bool) ⊕ Fin 3)

private def octicCoefficient (a b : K) : ℕ → K
  | 0 => a
  | 1 => 1
  | 7 => 1
  | 8 => b
  | _ => 0

/-- The octic has entries (a,1,0,0,0,0,0,1,b) by Hamming weight.
    Each of the eleven slots is independently binary. -/
def octicTimesW (a b : K) : OrdinaryTensor K (fun _ : OcticCubicSlot => Bool) :=
  fun p => octicCoefficient a b
    ((p (.inl false)).toNat + (p (.inl true)).toNat +
     ∑ i : Fin 3, ((p (.inr (.inl (i,false)))).toNat + (p (.inr (.inl (i,true)))).toNat)) *
    wEntry (p (.inr (.inr 0))) (p (.inr (.inr 1))) (p (.inr (.inr 2)))

private abbrev PairBit := Bool × Bool

private def foldPair (t : K) (out : Bool) (f : PairBit → K) : K :=
  if out then f (true,false)
  else f (false,false) - f (true,true) - t*f (true,false)

private def foldThree (a : K) (v : Fin 3 → Bool) (f : PairBit → PairBit → PairBit → K) : K :=
  foldPair a (v 0) fun x => foldPair 0 (v 1) fun y => foldPair 0 (v 2) fun z => f x y z

private theorem foldPair_sum {S : Type*} [Fintype S] (t : K) (out : Bool)
    (f : S → PairBit → K) :
    foldPair t out (fun p => ∑ s, f s p) = ∑ s, foldPair t out (f s) := by
  cases out <;> simp [foldPair, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem foldThree_sum {S : Type*} [Fintype S] (a : K) (v : Fin 3 → Bool)
    (f : S → PairBit → PairBit → PairBit → K) :
    foldThree a v (fun x y z => ∑ s, f s x y z) = ∑ s, foldThree a v (f s) := by
  simp only [foldThree, foldPair_sum]

private theorem foldThree_product (a l r : K) (v : Fin 3 → Bool) (f : Fin 3 → PairBit → K) :
    foldThree a v (fun x y z => l * (f 0 x * f 1 y * f 2 z) * r) =
      l * (foldPair a (v 0) (f 0) * foldPair 0 (v 1) (f 1) * foldPair 0 (v 2) (f 2)) * r := by
  cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;>
    simp [foldThree, foldPair, h₀, h₁, h₂] <;> ring

private def coordinate (i j : Bool) (x y z : PairBit) (w : Fin 3 → Bool) :
    OcticCubicSlot → Bool
  | .inl flag => if flag then j else i
  | .inr (.inl (n,side)) => if side then (![x,y,z] n).2 else (![x,y,z] n).1
  | .inr (.inr n) => w n

private theorem foldThree_target (a : K) (i j : Bool) (v w : Fin 3 → Bool) :
    foldThree a v (fun x y z => octicTimesW a (-a) (coordinate i j x y z w)) =
      (if i = j then 1 else 0) * (wEntry (v 0) (v 1) (v 2) * wEntry (w 0) (w 1) (w 2)) := by
  cases i <;> cases j <;> cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;>
    simp [foldThree, foldPair, octicTimesW, coordinate, Fin.sum_univ_three, octicCoefficient,
      h₀, h₁, h₂, wEntry]

private def atomPair (f : OcticCubicSlot → Bool → K) (n : Fin 3) (p : PairBit) : K :=
  f (.inr (.inl (n,false))) p.1 * f (.inr (.inl (n,true))) p.2

private theorem coordinate_atom (f : OcticCubicSlot → Bool → K)
    (i j : Bool) (x y z : PairBit) (w : Fin 3 → Bool) :
    (∏ m, f m (coordinate i j x y z w m)) =
      (f (.inl false) i * f (.inl true) j) *
      (atomPair f 0 x * atomPair f 1 y * atomPair f 2 z) *
      (∏ n, f (.inr (.inr n)) (w n)) := by
  simp [coordinate, atomPair, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_bool, Fin.prod_univ_three]
  ring

private def flagBit (i : Fin 2) : Bool := i == 1

private theorem flagBit_inj (i j : Fin 2) : flagBit i = flagBit j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private def restrictedAtom (a : K) (f : OcticCubicSlot → Bool → K) :
    (m : StabilizedSlot 2) → StabilizedIndex 2 2 m → K
  | .inl flag, b => f (.inl flag) (flagBit b)
  | .inr (n,j), b =>
    if n = 0 then foldPair (if j = 0 then a else 0) b (atomPair f j)
    else f (.inr (.inr j)) b

private theorem restrict_octic_decomposition (a : K) {r : ℕ}
    (h : HasOrdinaryDecomposition (octicTimesW a (-a)) r) :
    HasOrdinaryDecomposition (separatedIW (K := K) 2 2) r := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun s => restrictedAtom a (f s), fun p => ?_⟩
  let i := p (.inl false)
  let j := p (.inl true)
  let v := fun n => p (.inr (0,n))
  let w := fun n => p (.inr (1,n))
  have hh := foldThree_target a (flagBit i) (flagBit j) v w
  have hex (x y z : PairBit) : octicTimesW a (-a) (coordinate (flagBit i) (flagBit j) x y z w) =
      ∑ s, (f s (.inl false) (flagBit i) * f s (.inl true) (flagBit j)) *
        (atomPair (f s) 0 x * atomPair (f s) 1 y * atomPair (f s) 2 z) *
        (∏ n, f s (.inr (.inr n)) (w n)) :=
    (hf _).trans (Finset.sum_congr rfl fun s _ => coordinate_atom _ _ _ _ _ _ _)
  rw [show (fun x y z => octicTimesW a (-a) (coordinate (flagBit i) (flagBit j) x y z w)) = _
        from funext fun x => funext fun y => funext (hex x y)] at hh
  let left := fun s => f s (.inl false) (flagBit i) * f s (.inl true) (flagBit j)
  let right := fun s => ∏ n, f s (.inr (.inr n)) (w n)
  let term := fun s x y z => left s *
    (atomPair (f s) 0 x * atomPair (f s) 1 y * atomPair (f s) 2 z) * right s
  have hsum := (foldThree_sum a v term).symm.trans hh
  have hatom (s : Fin r) : foldThree a v (term s) =
      ∏ m, restrictedAtom a (f s) m (p m) := by
    rw [show foldThree a v (term s) = _ from
      foldThree_product a (left s) (right s) v (atomPair (f s))]
    simp [restrictedAtom, left, right, i, j, v, w, Fintype.prod_sum_type,
      Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_two, Fin.prod_univ_three]
    ring
  rw [← Finset.sum_congr rfl (fun s _ => hatom s)]
  simpa [separatedIW, powersW, flagBit_inj, Fin.prod_univ_two, i, j, v, w] using hsum.symm

/-- A restriction of three disjoint pairs maps the octic times W onto I₂ times
    two separate cubics, carrying every r-term decomposition to r terms. -/
theorem ordinaryRank_octic_opposite_W_ge_16 (a : K) :
    16 ≤ ordinaryRank (octicTimesW a (-a)) := by
  apply (ordinaryRankAtLeast_iff _ _).mp
  intro r hr
  exact rank_I2WW_ge_16_over_field r (restrict_octic_decomposition a hr)

#print axioms ordinaryRank_octic_opposite_W_ge_16

end WTensor
