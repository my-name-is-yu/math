import Mathlib

namespace H4.FieldCost

/-- The extension degree used for existence testing. -/
def extensionDegree (n : ℕ) : ℕ := Nat.clog 2 (4 * n)

theorem extensionDegree_bounds {n : ℕ} (hn : 0 < n) :
    0 < extensionDegree n ∧ 4 * n ≤ 2 ^ extensionDegree n ∧
      2 ^ extensionDegree n < 8 * n := by
  have hn' : 1 < 4 * n := by omega
  have hd := Nat.clog_pos (by decide : 1 < 2) hn'
  have hlo := Nat.le_pow_clog (by decide : 1 < 2) (4*n)
  have hhi := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
  have hs : (Nat.clog 2 (4 * n)).pred + 1 = Nat.clog 2 (4 * n) := Nat.succ_pred_eq_of_pos hd
  have he : 2 ^ Nat.clog 2 (4*n) = 2 ^ (Nat.clog 2 (4*n)).pred * 2 := by
    rw [← pow_succ, hs]
  unfold extensionDegree
  omega

/-- A degree-k monic binary polynomial is encoded by its k free low coefficients. -/
abbrev Word (k : ℕ) := Fin k → Bool

theorem candidate_count (k : ℕ) : Fintype.card (Word k) = 2 ^ k := by
  simp [Word]

open Polynomial in
/-- The leading coefficient is fixed; every lower coefficient is supplied exactly once. -/
noncomputable def monicFromCoeffs (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  X ^ d + ∑ i : Fin d, monomial i.val (c i)

open Polynomial in
theorem monicFromCoeffs_coeff_low {d : ℕ} (c : Fin d → ZMod 2) (k : Fin d) :
    (monicFromCoeffs d c).coeff k = c k := by
  classical
  rw [monicFromCoeffs, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt k.isLt), zero_add,
    finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    exact coeff_monomial_of_ne _ (fun h => hi (Fin.ext h.symm))
  · simp

open Polynomial in
theorem monicFromCoeffs_coeff_high {d k : ℕ} (c : Fin d → ZMod 2) (hk : d ≤ k) :
    (monicFromCoeffs d c).coeff k = if k = d then 1 else 0 := by
  rw [monicFromCoeffs, coeff_add, coeff_X_pow, finsetSum_coeff]
  suffices h : (∑ i : Fin d, (monomial i.val (c i)).coeff k) = 0 by
    rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  exact coeff_monomial_of_ne _ (by omega)

open Polynomial in
theorem monicFromCoeffs_spec {d : ℕ} (c : Fin d → ZMod 2) :
    (monicFromCoeffs d c).Monic ∧ (monicFromCoeffs d c).natDegree = d := by
  have hdeg : (monicFromCoeffs d c).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
      rw [monicFromCoeffs_coeff_high c hk.le, if_neg hk.ne'])
  have hc : (monicFromCoeffs d c).coeff d = 1 := by
    simp [monicFromCoeffs_coeff_high c le_rfl]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one d hdeg hc,
    le_antisymm hdeg (le_natDegree_of_ne_zero (hc ▸ one_ne_zero))⟩

open Polynomial in
/-- Enumeration has neither duplicate candidates nor omitted monic polynomials. -/
noncomputable def monicCoeffsEquiv (d : ℕ) :
    (Fin d → ZMod 2) ≃ {p : Polynomial (ZMod 2) // p.Monic ∧ p.natDegree = d} where
  toFun c := ⟨monicFromCoeffs d c, monicFromCoeffs_spec c⟩
  invFun p i := p.val.coeff i
  left_inv c := funext (monicFromCoeffs_coeff_low c)
  right_inv p := by
    apply Subtype.ext
    apply Polynomial.ext
    intro k
    change (monicFromCoeffs d (fun i => p.val.coeff i)).coeff k = p.val.coeff k
    rcases lt_trichotomy k d with h | h | h
    · exact monicFromCoeffs_coeff_low _ ⟨k, h⟩
    · subst k
      have hc : p.val.coeff d = 1 := by
        calc
          p.val.coeff d = p.val.coeff p.val.natDegree := congrArg p.val.coeff p.property.2.symm
          _ = 1 := by rw [coeff_natDegree, p.property.1.leadingCoeff]
      simp [monicFromCoeffs_coeff_high _ le_rfl, hc]
    · rw [monicFromCoeffs_coeff_high _ h.le, if_neg h.ne', coeff_eq_zero_of_natDegree_lt]
      rwa [p.property.2]

/-- Encoding each GF(2) coefficient by one bit preserves the enumeration. -/
noncomputable def monicWordsEquiv (d : ℕ) :
    Word d ≃ {p : Polynomial (ZMod 2) // p.Monic ∧ p.natDegree = d} :=
  (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivOfCardEq (by simp))).trans (monicCoeffsEquiv d)

/-- A residue is indexed by its coefficients in the power basis of the chosen modulus. -/
noncomputable def quotientWordsEquiv {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    Word p.natDegree ≃ AdjoinRoot p :=
  (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivOfCardEq (by simp))).trans
    (AdjoinRoot.powerBasis hp.ne_zero).basis.equivFun.toEquiv.symm

theorem quotient_card {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    Nat.card (AdjoinRoot p) = 2 ^ p.natDegree := by
  rw [← Nat.card_congr (quotientWordsEquiv hp), Nat.card_eq_fintype_card]
  exact candidate_count _

/-- The trial-divisor loop at depth k adds the 2^k monic words of degree k. -/
def divisorCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorCount k + Fintype.card (Word (k + 1))

theorem divisorCount_exact (k : ℕ) : divisorCount k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [divisorCount, candidate_count, pow_succ']
    omega

theorem divisorCount_le (d : ℕ) : divisorCount (d / 2) ≤ 2 * 2 ^ (d / 2) := by
  have h := divisorCount_exact (d / 2)
  rw [pow_succ'] at h
  omega

/-- The small-factor test detects every reducible monic polynomial of positive degree. -/
theorem trialDivisors_iff_irreducible {K : Type*} [Field K] [DecidableEq K]
    {p : Polynomial K} (hp : p.Monic) (hd : 0 < p.natDegree) :
    (∀ q : Polynomial K, q.Monic → 0 < q.natDegree →
      q.natDegree ≤ p.natDegree / 2 → ¬ q ∣ p) ↔ Irreducible p := by
  constructor
  · intro h
    refine ⟨fun hu => (Nat.ne_of_gt hd) (Polynomial.natDegree_eq_zero_of_isUnit hu), ?_⟩
    intro a b hab
    by_contra! hn
    have ha : a ≠ 0 := by
      intro hz
      apply hp.ne_zero
      simp [hab, hz]
    have hb : b ≠ 0 := by
      intro hz
      apply hp.ne_zero
      simp [hab, hz]
    have hsum : p.natDegree = a.natDegree + b.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha hb]
    have hpos {r : Polynomial K} (hr : r ≠ 0) (hu : ¬ IsUnit r) : 0 < r.natDegree := by
      by_contra! hz
      have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
      apply hu
      rw [he]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro hz; exact hr (by nth_rw 1 [he]; simp [hz])))
    have check {r : Polynomial K} (hr : r ≠ 0) (hu : ¬ IsUnit r) (hrp : r ∣ p)
        (hs : r.natDegree ≤ p.natDegree / 2) : False := by
      have he : (normalize r).natDegree = r.natDegree := by
        rw [normalize_apply, mul_comm, Polynomial.coe_normUnit,
          Polynomial.natDegree_C_mul_of_isUnit (Units.isUnit _)]
      apply h (normalize r) (Polynomial.monic_normalize hr)
      · simpa only [he] using hpos hr hu
      · simpa only [he] using hs
      · simpa using hrp
    by_cases hsmall : a.natDegree ≤ p.natDegree / 2
    · exact check ha hn.1 ⟨b, hab⟩ hsmall
    · exact check hb hn.2 ⟨a, by rw [hab, mul_comm]⟩ (by omega)
  · intro hi q hq hqd hs ⟨r, hqr⟩
    have hr : r ≠ 0 := by
      intro hz
      exact hp.ne_zero (by simp [hqr, hz])
    have hsum : p.natDegree = q.natDegree + r.natDegree := by
      rw [hqr, Polynomial.natDegree_mul hq.ne_zero hr]
    rcases hi.isUnit_or_isUnit hqr with hu | hu
    · exact (Nat.ne_of_gt hqd) (Polynomial.natDegree_eq_zero_of_isUnit hu)
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega

/-- Existence follows from a primitive element of the finite field of cardinal 2^d. -/
theorem exists_monic_irreducible {d : ℕ} (hd : 0 < d) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ Irreducible p ∧ p.natDegree = d := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 d)
  have hi : IsIntegral (ZMod 2) a :=
    Algebra.IsIntegral.isIntegral a
  exact ⟨minpoly (ZMod 2) a, minpoly.monic hi, minpoly.irreducible hi,
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) a).mp ha).trans
      (GaloisField.finrank 2 (Nat.ne_of_gt hd))⟩

/-- Sequential bit slots. The cubic bound charges up to two products per exponent bit. -/
def addCost (d : ℕ) := 4 * d
def windowCost (width : ℕ) := 4 * width + 1
def trialDivisionCost (d : ℕ) := (d + 1) * windowCost (d / 2 + 1) + 3 * (d + 1)
def productCost (d : ℕ) := 4 * d + d * (4 * d + 1) + (d - 1) * windowCost (d + 1)
def inverseCost (d : ℕ) := d * (2 * productCost d + 1) + d
def preparationCost (d : ℕ) :=
  2 ^ d * (3 * (d + 1) +
    divisorCount (d / 2) * (3 * (d + 1) + trialDivisionCost d))

theorem trialDivisionCost_le {d : ℕ} (hd : 0 < d) :
    trialDivisionCost d ≤ 18 * d ^ 2 := by
  have h₁ : d + 1 ≤ 2 * d := by omega
  have h₂ : windowCost (d / 2 + 1) + 3 ≤ 9 * d := by unfold windowCost; omega
  calc
    trialDivisionCost d = (d + 1) * (windowCost (d / 2 + 1) + 3) := by
      unfold trialDivisionCost
      ring
    _ ≤ _ := (Nat.mul_le_mul h₁ h₂).trans (by ring_nf; rfl)

theorem productCost_le {d : ℕ} (hd : 0 < d) : productCost d ≤ 14 * d ^ 2 := by
  have h : d - 1 + 1 = d := by omega
  have h' : d ≤ d ^ 2 := by
    simpa [pow_two] using (Nat.mul_le_mul_left d hd)
  have he : productCost d + 5 = 8 * d ^ 2 + 6 * d := by
    have hs : (d - 1) * windowCost (d + 1) + windowCost (d + 1) =
        d * windowCost (d + 1) := by rw [← Nat.add_one_mul, h]
    unfold windowCost at hs
    unfold productCost windowCost
    linear_combination hs
  omega

theorem inverseCost_le {d : ℕ} (hd : 0 < d) : inverseCost d ≤ 30 * d ^ 3 := by
  have h : d ≤ d ^ 3 := by
    calc
      d = d * 1 := by simp
      _ ≤ d * d ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hd)
      _ = d ^ 3 := by ring
  unfold inverseCost
  calc
    _ ≤ d * (2 * (14 * d ^ 2) + 1) + d :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (productCost_le hd)) 1)) _
    _ = 28 * d ^ 3 + (d + d) := by ring
    _ ≤ 30 * d ^ 3 := by omega

theorem preparationCost_le {d : ℕ} (hd : 0 < d) :
    preparationCost d ≤ 54 * 2 ^ d * 2 ^ (d / 2) * d ^ 2 := by
  have h₁ : 3 * (d + 1) ≤ 6 * d ^ 2 := by
    have : d ≤ d ^ 2 := by
      simpa [pow_two] using (Nat.mul_le_mul_left d hd)
    omega
  have h₂ : 3 * (d + 1) + trialDivisionCost d ≤ 24 * d ^ 2 := by
    have := trialDivisionCost_le hd
    omega
  have h₃ : 3 * (d + 1) ≤ 6 * 2 ^ (d / 2) * d ^ 2 := by
    calc
      _ ≤ 6 * d ^ 2 := h₁
      _ ≤ (6 * 2 ^ (d / 2)) * d ^ 2 :=
        Nat.mul_le_mul_right _ (by
          have hp : 1 ≤ 2 ^ (d / 2) := Nat.one_le_pow _ _ (by decide)
          simpa using (Nat.mul_le_mul_left 6 hp))
  unfold preparationCost
  calc
    _ ≤ 2 ^ d * (6 * 2 ^ (d / 2) * d ^ 2 +
          (2 * 2 ^ (d / 2)) * (24 * d ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add h₃ (Nat.mul_le_mul (divisorCount_le d) h₂))
    _ = _ := by ring

theorem halfPower_sq_le (d : ℕ) : (2 ^ (d / 2)) ^ 2 ≤ 2 ^ d := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Fixed-width exponentiation scans all d slots, including leading zeros. -/
theorem inverse_exponent_fits (d : ℕ) : 2 ^ d - 2 < 2 ^ d := by
  have : 0 < 2 ^ d := by positivity
  omega

theorem inverse_eq_power {K : Type*} [Field K] [Fintype K]
    {d : ℕ} (hd : 0 < d) (hK : Fintype.card K = 2 ^ d) {a : K} (ha : a ≠ 0) :
    a ^ (2 ^ d - 2) = a⁻¹ := by
  have hpow := FiniteField.pow_card_sub_one_eq_one a ha
  rw [hK] at hpow
  have htwo : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hd
  apply eq_inv_of_mul_eq_one_right
  rw [← pow_succ']
  convert hpow using 2
  omega

/-- Little-endian exponent bits. The recursive call handles the more significant bits. -/
def exponentValue : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * exponentValue bs + b.toNat

/-- The square is shared, so a one bit adds just one multiplication. -/
def binaryPower {K : Type*} [Monoid K] (a : K) : List Bool → K
  | [] => 1
  | b :: bs =>
    let p := binaryPower a bs
    let square := p * p
    if b then square * a else square

theorem binaryPower_eq_pow {K : Type*} [Monoid K] (a : K) (bits : List Bool) :
    binaryPower a bits = a ^ exponentValue bits := by
  induction bits with
  | nil => simp [binaryPower, exponentValue]
  | cons b bs ih =>
    cases b <;> simp [binaryPower, exponentValue, ih, two_mul, pow_add]

/-- Each emitted multiplication has the same width-d bit cost. -/
def exponentProducts : List Bool → ℕ
  | [] => 0
  | b :: bs => exponentProducts bs + 1 + b.toNat

theorem exponentProducts_le (bits : List Bool) : exponentProducts bits ≤ 2 * bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih => cases b <;> simp [exponentProducts] <;> omega

/-- The bit assignment is a product of one width-d word for each of e arcs. -/
abbrev RandomInput (e d : ℕ) := Fin e → Word d

def randomInput_equiv (e d : ℕ) : RandomInput e d ≃ (Fin (e * d) → Bool) :=
  (Equiv.curry (Fin e) (Fin d) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem randomInput_count (e d : ℕ) : Fintype.card (RandomInput e d) = 2 ^ (e * d) := by
  rw [Fintype.card_congr (randomInput_equiv e d)]
  exact candidate_count (e * d)

/-- The uniform input assignment can be transported bijectively to any field of this size. -/
noncomputable def fieldSamplingEquiv (e d : ℕ) (K : Type*) [Fintype K]
    (hK : Fintype.card K = 2 ^ d) : RandomInput e d ≃ (Fin e → K) :=
  Equiv.arrowCongr (Equiv.refl _) ((Fintype.equivOfCardEq ((candidate_count d).trans hK.symm))
    : Word d ≃ K)

end H4.FieldCost
