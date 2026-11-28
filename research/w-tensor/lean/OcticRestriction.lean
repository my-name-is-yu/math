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

private def flagShift (a b : K) (i : Bool) := if i then -b else a

private theorem foldThree_target (a b : K) (i j : Bool) (v w : Fin 3 → Bool) :
    foldThree (flagShift a b i) v (fun x y z => octicTimesW a b (coordinate i j x y z w)) =
      (if i = j then 1 else 0) * (wEntry (v 0) (v 1) (v 2) * wEntry (w 0) (w 1) (w 2)) := by
  cases i <;> cases j <;> cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;>
    simp [foldThree, foldPair, octicTimesW, coordinate, Fin.sum_univ_three, octicCoefficient,
      h₀, h₁, h₂, wEntry, flagShift]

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

private theorem folded_row (a b : K) {r : ℕ} (f : Fin r → OcticCubicSlot → Bool → K)
    (hf : ∀ p, octicTimesW a b p = ∑ s, ∏ m, f s m (p m))
    (i j : Fin 2) (v w : Fin 3 → Bool) :
    (∑ s, (f s (.inl false) (flagBit i) * f s (.inl true) (flagBit j)) *
      (foldPair (flagShift a b (flagBit i)) (v 0) (atomPair (f s) 0) *
       foldPair 0 (v 1) (atomPair (f s) 1) * foldPair 0 (v 2) (atomPair (f s) 2)) *
      ∏ n, f s (.inr (.inr n)) (w n)) =
      scalarIdentity i j * (wEntry (v 0) (v 1) (v 2) * wEntry (w 0) (w 1) (w 2)) := by
  let t := flagShift a b (flagBit i)
  let left := fun s => f s (.inl false) (flagBit i) * f s (.inl true) (flagBit j)
  let right := fun s => ∏ n, f s (.inr (.inr n)) (w n)
  let term := fun s x y z => left s *
    (atomPair (f s) 0 x * atomPair (f s) 1 y * atomPair (f s) 2 z) * right s
  have hh := foldThree_target a b (flagBit i) (flagBit j) v w
  have hex (x y z : PairBit) : octicTimesW a b (coordinate (flagBit i) (flagBit j) x y z w) =
      ∑ s, term s x y z :=
    (hf _).trans (Finset.sum_congr rfl fun s _ => coordinate_atom _ _ _ _ _ _ _)
  rw [show (fun x y z => octicTimesW a b (coordinate (flagBit i) (flagBit j) x y z w)) = _
        from funext fun x => funext fun y => funext (hex x y)] at hh
  have hsum := (foldThree_sum t v term).symm.trans hh
  have heq (s : Fin r) : foldThree t v (term s) = _ :=
    foldThree_product t (left s) (right s) v (atomPair (f s))
  simp_rw [heq] at hsum
  simpa only [flagBit_inj, scalarIdentity] using hsum

/-- Split each term by the first flag. Only the left vector of the first
    cubic uses the label-dependent shear. The right side and both hinges
    are shared by the two pieces. -/
private def foldedAtoms {r : ℕ} (a b : K) (f : Fin r → OcticCubicSlot → Bool → K) :
    WAtoms K (Fin 2) (Fin r × Fin 2) (Fin 2) where
  first := fun (s,l) i => if l = i then f s (.inl false) (flagBit i) else 0
  second := fun (s,_) j => f s (.inl true) (flagBit j)
  left := fun (s,l) n =>
    if n = 0 then fun bit => foldPair (flagShift a b (flagBit l)) bit (atomPair (f s) 0)
    else f s (.inr (.inr 0))
  right := fun (s,_) n =>
    if n = 0 then fun bit => foldPair 0 bit (atomPair (f s) 1)
    else f s (.inr (.inr 1))
  hinge := fun (s,_) n =>
    if n = 0 then fun bit => foldPair 0 bit (atomPair (f s) 2)
    else f s (.inr (.inr 2))

private theorem folded_moments (a b : K) {r : ℕ} (f : Fin r → OcticCubicSlot → Bool → K)
    (hf : ∀ p, octicTimesW a b p = ∑ s, ∏ m, f s m (p m)) :
    (foldedAtoms a b f).MomentEquations := by
  intro i j c
  let v : Fin 3 → Bool := ![(c 0).1, (c 0).2.1, (c 0).2.2]
  let w : Fin 3 → Bool := ![(c 1).1, (c 1).2.1, (c 1).2.2]
  have hp := folded_row a b f hf i j v w
  rw [Fintype.sum_prod_type]
  simp [foldedAtoms, WAtoms.node, localCoordinate, Fin.prod_univ_two, ite_mul]
  simpa [v, w, Fin.prod_univ_three, mul_assoc] using hp

private theorem octic_lower_infinite [Infinite K] (a b : K) :
    OrdinaryRankAtLeast (octicTimesW a b) 16 := by
  intro r h
  obtain ⟨f,hf⟩ := h
  have hcount := shared_right_atom_count (foldedAtoms a b f) (folded_moments a b f hf)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hsize : Fintype.card (GramIndex (Fin 2) (Fin 2)) = 16 := by decide
  simpa only [hsize, Fintype.card_fin] using hcount

private theorem map_octicTimesW {L : Type*} [Field L] (φ : K →+* L) (a b : K)
    (p : OcticCubicSlot → Bool) :
    φ (octicTimesW a b p) = octicTimesW (φ a) (φ b) p := by
  unfold octicTimesW
  rw [map_mul]
  congr 1
  · unfold octicCoefficient
    split <;> simp
  · cases p (.inr (.inr 0)) <;> cases p (.inr (.inr 1)) <;> cases p (.inr (.inr 2)) <;>
      simp [wEntry]

/-- All eleven original modes are separate, and both endpoint coefficients
    are arbitrary. The split labels in the proof cost one Gram column per
    original atom. -/
theorem ordinaryRank_octic_W_ge_16 (a b : K) :
    16 ≤ ordinaryRank (octicTimesW a b) := by
  apply (ordinaryRankAtLeast_iff _ _).mp
  intro r hr
  let E := FractionRing (Polynomial K)
  letI : Infinite E := Infinite.of_injective (algebraMap (Polynomial K) E)
    (IsFractionRing.injective _ _)
  let φ : K →+* E := (algebraMap (Polynomial K) E).comp Polynomial.C
  have hE := map_decomposition φ hr
  simp only [map_octicTimesW] at hE
  exact octic_lower_infinite (φ a) (φ b) r hE

theorem ordinaryRank_octic_opposite_W_ge_16 (a : K) :
    16 ≤ ordinaryRank (octicTimesW a (-a)) := ordinaryRank_octic_W_ge_16 a (-a)

#print axioms ordinaryRank_octic_W_ge_16
#print axioms ordinaryRank_octic_opposite_W_ge_16

end WTensor
