import ConcreteRanks
import Mathlib.RingTheory.Localization.FractionRing

open scoped BigOperators

namespace WTensor

variable {K L : Type*} [Field K] [Field L]

/-- Mapping the coordinates of each individual factor carries a decomposition
    over the original field to one of the same length in the extension. -/
theorem map_decomposition (f : K →+* L) {Mode : Type*} [Fintype Mode]
    {Basis : Mode → Type*} {T : OrdinaryTensor K Basis} {r : ℕ}
    (hT : HasOrdinaryDecomposition T r) :
    HasOrdinaryDecomposition (fun p => f (T p)) r := by
  obtain ⟨factor, hfactor⟩ := hT
  refine ⟨fun s m x => f (factor s m x), fun p => ?_⟩
  simp only [hfactor, map_sum, map_prod]

private theorem map_wEntry (f : K →+* L) (x y z : Bool) :
    f (wEntry x y z) = wEntry x y z := by
  cases x <;> cases y <;> cases z <;> simp [wEntry]

theorem map_powersW (f : K →+* L) (m : ℕ) (p : WSlot m → Bool) :
    f (powersW m p) = powersW m p := by
  simp only [powersW, map_prod, map_wEntry]

private theorem map_separatedIW (f : K →+* L) (k m : ℕ)
    (p : (j : StabilizedSlot m) → StabilizedIndex k m j) :
    f (separatedIW k m p) = separatedIW k m p := by
  unfold separatedIW
  rw [map_mul, map_powersW]
  split <;> simp

/-- Use an infinite field when choosing the test parameters. Even over a
    finite input field, a proposed short decomposition maps to this field. -/
private theorem powersW_lower_over_field (m n : ℕ)
    (h : ∀ (F : Type u) [Field F] [Infinite F],
      OrdinaryRankAtLeast (powersW (K := F) m) n) {F : Type u} [Field F] :
    OrdinaryRankAtLeast (powersW (K := F) m) n := by
  let E := FractionRing (Polynomial F)
  letI : Infinite E := Infinite.of_injective (algebraMap (Polynomial F) E)
    (IsFractionRing.injective _ _)
  intro r hT
  let f : F →+* E := (algebraMap (Polynomial F) E).comp Polynomial.C
  obtain hE := map_decomposition f hT
  simp only [map_powersW] at hE
  exact h E r hE

private theorem separatedIW_lower_over_field (k m n : ℕ)
    (h : ∀ (F : Type u) [Field F] [Infinite F],
      OrdinaryRankAtLeast (separatedIW (K := F) k m) n) {F : Type u} [Field F] :
    OrdinaryRankAtLeast (separatedIW (K := F) k m) n := by
  let E := FractionRing (Polynomial F)
  letI : Infinite E := Infinite.of_injective (algebraMap (Polynomial F) E)
    (IsFractionRing.injective _ _)
  intro r hT
  let f : F →+* E := (algebraMap (Polynomial F) E).comp Polynomial.C
  obtain hE := map_decomposition f hT
  simp only [map_separatedIW] at hE
  exact h E r hE

theorem rank_W_ge_3_over_field : OrdinaryRankAtLeast (powersW (K := K) 1) 3 :=
  powersW_lower_over_field 1 3 (fun _ _ _ => rank_W_ge_3)

theorem rank_I2W_ge_6_over_field : OrdinaryRankAtLeast (separatedIW (K := K) 2 1) 6 :=
  separatedIW_lower_over_field 2 1 6 (fun _ _ _ => rank_I2W_ge_6)

theorem rank_WW_ge_8_over_field : OrdinaryRankAtLeast (powersW (K := K) 2) 8 :=
  powersW_lower_over_field 2 8 (fun _ _ _ => rank_WW_ge_8)

theorem rank_I2WW_ge_16_over_field : OrdinaryRankAtLeast (separatedIW (K := K) 2 2) 16 :=
  separatedIW_lower_over_field 2 2 16 (fun _ _ _ => rank_I2WW_ge_16)

theorem rank_WWW_ge_20_over_field : OrdinaryRankAtLeast (powersW (K := K) 3) 20 :=
  powersW_lower_over_field 3 20 (fun _ _ _ => rank_WWW_ge_20)

theorem ordinaryRank_W_ge_3 : 3 ≤ ordinaryRank (powersW (K := K) 1) :=
  (ordinaryRankAtLeast_iff _ _).mp rank_W_ge_3_over_field

theorem ordinaryRank_I2W_ge_6 : 6 ≤ ordinaryRank (separatedIW (K := K) 2 1) :=
  (ordinaryRankAtLeast_iff _ _).mp rank_I2W_ge_6_over_field

theorem ordinaryRank_WW_ge_8 : 8 ≤ ordinaryRank (powersW (K := K) 2) :=
  (ordinaryRankAtLeast_iff _ _).mp rank_WW_ge_8_over_field

theorem ordinaryRank_I2WW_ge_16 : 16 ≤ ordinaryRank (separatedIW (K := K) 2 2) :=
  (ordinaryRankAtLeast_iff _ _).mp rank_I2WW_ge_16_over_field

theorem ordinaryRank_WWW_ge_20 : 20 ≤ ordinaryRank (powersW (K := K) 3) :=
  (ordinaryRankAtLeast_iff _ _).mp rank_WWW_ge_20_over_field

#print axioms ordinaryRank_W_ge_3
#print axioms ordinaryRank_I2W_ge_6
#print axioms ordinaryRank_WW_ge_8
#print axioms ordinaryRank_I2WW_ge_16
#print axioms ordinaryRank_WWW_ge_20

end WTensor
