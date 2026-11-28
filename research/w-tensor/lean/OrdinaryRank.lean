import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Lattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace WTensor

variable {K : Type*} [Field K]

/-- A tensor in chosen bases, with one independent index for each mode. -/
def OrdinaryTensor {Mode : Type*} (K : Type*) (Basis : Mode → Type*) :=
  (∀ m, Basis m) → K

/-- Existence of a sum of r elementary tensors. Each factor depends on
    exactly one mode index, and a zero factor can pad a decomposition
    when the set of modes is nonempty. -/
def HasOrdinaryDecomposition {Mode : Type*} [Fintype Mode] {Basis : Mode → Type*}
    (T : OrdinaryTensor K Basis) (r : ℕ) : Prop :=
  ∃ factor : Fin r → ∀ m, Basis m → K,
    ∀ p, T p = ∑ s, ∏ m, factor s m (p m)

/-- A lower bound for the ordinary rank, expressed without needing to construct
    an upper bound to define the minimum. -/
def OrdinaryRankAtLeast {Mode : Type*} [Fintype Mode] {Basis : Mode → Type*}
    (T : OrdinaryTensor K Basis) (n : ℕ) : Prop :=
  ∀ r, HasOrdinaryDecomposition T r → n ≤ r

/-- The minimum number of elementary tensors in a finite coordinate
    decomposition. For nonempty finite mode sets, the minimum is attained
    by the existence proof below. -/
noncomputable def ordinaryRank {Mode : Type*} [Fintype Mode] {Basis : Mode → Type*}
    (T : OrdinaryTensor K Basis) : ℕ :=
  sInf {r | HasOrdinaryDecomposition T r}

/-- Each entry can be carried by a single product of coordinate vectors. -/
theorem has_coordinate_decomposition {Mode : Type*} [Fintype Mode] [Nonempty Mode]
    {Basis : Mode → Type*} [∀ m, Fintype (Basis m)] (T : OrdinaryTensor K Basis) :
    ∃ r, HasOrdinaryDecomposition T r := by
  classical
  let m₀ : Mode := Classical.choice ‹Nonempty Mode›
  let Coordinate := (m : Mode) → Basis m
  let r := Fintype.card Coordinate
  let e : Fin r ≃ Coordinate := (Fintype.equivFin Coordinate).symm
  let f (q : Coordinate) (m : Mode) (x : Basis m) : K :=
    if q m = x then (if m = m₀ then T q else 1) else 0
  refine ⟨r, fun s => f (e s), fun p => ?_⟩
  have hf (q : Coordinate) :
      (∏ m, f q m (p m)) = (if q = p then T p else 0) := by
    by_cases h : q = p
    · subst q
      rw [if_pos rfl, Fintype.prod_eq_single m₀]
      · simp [f]
      · intro m hm
        simp [f, hm]
    · rw [if_neg h]
      have hex : ∃ m, q m ≠ p m := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨m, hm⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [f, hm])
  have hsum : (∑ s : Fin r, ∏ m, f (e s) m (p m)) =
      ∑ q : Coordinate, ∏ m, f q m (p m) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]
  simp_rw [hf]
  rw [Finset.sum_eq_single p] <;> simp_all

theorem ordinaryRankAtLeast_iff {Mode : Type*} [Fintype Mode] [Nonempty Mode]
    {Basis : Mode → Type*} [∀ m, Fintype (Basis m)] (T : OrdinaryTensor K Basis) (n : ℕ) :
    OrdinaryRankAtLeast T n ↔ n ≤ ordinaryRank T := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := has_coordinate_decomposition T
    exact h _ (Nat.sInf_mem (s := {r | HasOrdinaryDecomposition T r}) ⟨r, hr⟩)
  · intro h r hr
    exact h.trans (Nat.sInf_le (show r ∈ {s | HasOrdinaryDecomposition T s} from hr))

abbrev WSlot (m : ℕ) := Fin m × Fin 3
abbrev StabilizedSlot (m : ℕ) := Bool ⊕ WSlot m

abbrev StabilizedIndex (k m : ℕ) : StabilizedSlot m → Type
  | .inl _ => Fin k
  | .inr _ => Bool

instance (k m : ℕ) (j : StabilizedSlot m) : Fintype (StabilizedIndex k m j) := by
  cases j <;> infer_instance

/-- W in its three original binary modes. -/
def wEntry (x y z : Bool) : K :=
  match x, y, z with
  | true, false, false | false, true, false | false, false, true => 1
  | _, _, _ => 0

def powersW (m : ℕ) : OrdinaryTensor K (fun _ : WSlot m => Bool) :=
  fun p => ∏ i : Fin m, wEntry (p (i, 0)) (p (i, 1)) (p (i, 2))

def separatedIW (k m : ℕ) : OrdinaryTensor K (StabilizedIndex k m) :=
  fun p =>
    (if p (.inl false) = p (.inl true) then 1 else 0) *
      powersW m (fun i => p (.inr i))

/-- A matrix certificate of full rank forces at least as many summands as
    the size of the certificate. The proof uses the actual matrix rank. -/
theorem card_le_of_matrix_factorization {Index Atom : Type*}
    [Fintype Index] [Fintype Atom] [DecidableEq Index]
    (G : Matrix Index Index K) (L : Matrix Index Atom K) (R : Matrix Atom Index K)
    (factorization : G = L * R) (nonzero : G.det ≠ 0) :
    Fintype.card Index ≤ Fintype.card Atom := by
  have unit : IsUnit G := G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nonzero)
  calc
    Fintype.card Index = G.rank := (G.rank_of_isUnit unit).symm
    _ = (L * R).rank := by rw [factorization]
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card Atom := L.rank_le_card_width

#print axioms ordinaryRankAtLeast_iff
#print axioms card_le_of_matrix_factorization

end WTensor
