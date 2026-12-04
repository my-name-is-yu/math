import Core.Principle
import Mathlib.RingTheory.PowerSeries.Log

namespace Cumulant
open Finset Equiv Equiv.Perm Matrix

variable {i j R : Type*} [Fintype i] [Fintype j] [CommRing R]

/-- Supply strict precedence explicitly so concatenating two orders requires no typeclass reindexing. -/
def invs (r : i → i → Bool) (σ : Perm i) : ℕ :=
  ∑ x, ∑ y, if r x y && r (σ y) (σ x) then 1 else 0

def blockOrder (r : i → i → Bool) (s : j → j → Bool) : i ⊕ j → i ⊕ j → Bool
  | .inl x, .inl y => r x y
  | .inr x, .inr y => s x y
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false

theorem invs_block (r : i → i → Bool) (s : j → j → Bool) (σ : Perm i) (τ : Perm j) :
    invs (blockOrder r s) (σ.sumCongr τ) = invs r σ + invs s τ := by
  simp only [invs, Fintype.sum_sum_type, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, blockOrder]
  simp

noncomputable def D [DecidableEq i] (q : R) (r : i → i → Bool) (A : Matrix i i R) : R :=
  ∑ σ : Perm i, q^(invs r σ) * ∏ x, A x (σ x)

-- Restriction to block-preserving permutations follows Mathlib's det_fromBlocks_zero₂₁.
set_option backward.isDefEq.respectTransparency false in
theorem D_block [DecidableEq i] [DecidableEq j] (q : R) (r : i → i → Bool) (s : j → j → Bool)
    (A : Matrix i i R) (B : Matrix j j R) :
    D q (blockOrder r s) (fromBlocks A 0 0 B) = D q r A * D q s B := by
  classical
    unfold D
    convert!
      Eq.symm <|
        sum_subset (M := R) (subset_univ ((sumCongrHom i j).range : Set (Perm (i ⊕ j))).toFinset) ?_
    · simp_rw [sum_mul_sum, ← sum_product', univ_product_univ]
      refine sum_nbij (fun σ ↦ σ.fst.sumCongr σ.snd) ?_ ?_ ?_ ?_
      · intro σ₁₂ _
        simp
      · intro σ₁ _ σ₂ _
        dsimp only
        intro h
        have h2 : ∀ x, Perm.sumCongr σ₁.fst σ₁.snd x = Perm.sumCongr σ₂.fst σ₂.snd x :=
          DFunLike.congr_fun h
        simp only [Sum.map_inr, Sum.map_inl, Perm.sumCongr_apply, Sum.forall, Sum.inl.injEq,
          Sum.inr.injEq] at h2
        ext x
        · exact h2.left x
        · exact h2.right x
      · intro σ hσ
        rw [mem_coe, Set.mem_toFinset] at hσ
        obtain ⟨σ₁₂, hσ₁₂⟩ := hσ
        use σ₁₂
        rw [← hσ₁₂]
        simp
      · simp only [forall_prop_of_true, Prod.forall, mem_univ]
        intro σ₁ σ₂
        rw [Fintype.prod_sum_type]
        simp_rw [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, fromBlocks_apply₁₁,
          fromBlocks_apply₂₂]
        rw [invs_block, pow_add]
        ring
    · rintro σ - hσn
      have h1 : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
        rw [Set.mem_toFinset] at hσn
        simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
          mt mem_sumCongrHom_range_of_perm_mapsTo_inl hσn
      obtain ⟨a, ha⟩ := not_forall.mp h1
      rcases hx : σ (Sum.inl a) with a2 | b
      · have hn := (not_exists.mp ha) a2
        exact absurd hx.symm hn
      · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)), mul_zero]
        rw [hx, fromBlocks_apply₁₂, Matrix.zero_apply]


open PowerSeries

/-- Second coefficient of the actual formal logarithm of any normalized rational series. -/
theorem log_second (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    coeff 2 (logOf f) = coeff 2 f - (coeff 1 f)^2 / 2 := by
  have h₀ : constantCoeff (f-1) = 0 := by simp [hf]
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr h₀
  have h1 : coeff 1 f = constantCoeff g := by
    have h := congrArg (coeff 1) hg
    simpa [coeff_zero_eq_constantCoeff] using h
  have h2 : coeff 2 f = coeff 1 g := by
    have h := congrArg (coeff 2) hg
    simpa [] using h
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' h₀),
      finsum_eq_sum_of_support_subset (s := range 3) _ ?_]
  · rw [hg, h1, h2]
    norm_num [sum_range_succ, coeff_log, mul_pow, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff, Algebra.smul_def]
    ring
  · intro n hn
    by_contra! h
    have hn' : ¬ n ≤ 2 := by
      have hh : 3 ≤ n := by simpa using h
      omega
    exact hn (by simp [hg, mul_pow, coeff_X_pow_mul', hn'])

end Cumulant

namespace Cumulant
open Finset Equiv Matrix
variable {n : ℕ}

theorem invs_fin (σ : Perm (Fin n)) :
    invs (fun i j => decide (i < j)) σ = (MarkedSign.invs σ).card := by
  classical
  unfold invs MarkedSign.invs
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem D_neg_one {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    D (-1) (fun i j => decide (i < j)) A = A.det := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  unfold D
  apply sum_congr rfl
  intro σ _
  rw [invs_fin, MarkedSign.sign_eq]
  simp

/-- Unnormalized polynomial D_A(X-1) in row convention. -/
noncomputable def shifted (A : Matrix (Fin n) (Fin n) ℚ) : Polynomial ℚ :=
  D (Polynomial.X + Polynomial.C (-1)) (fun i j => decide (i < j)) (A.map Polynomial.C)

theorem shifted_coeff (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (shifted A).coeff k = ∑ σ : Perm (Fin n),
      (-1:ℚ)^((MarkedSign.invs σ).card-k) * ((MarkedSign.invs σ).card.choose k : ℚ) *
        ∏ i, A i (σ i) := by
  classical
  simp only [shifted, D, Polynomial.finsetSum_coeff, invs_fin, Matrix.map_apply, ← map_prod,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow]

theorem shifted_zero (A : Matrix (Fin n) (Fin n) ℚ) : (shifted A).coeff 0 = A.det := by
  rw [shifted_coeff, ← D_neg_one, D]
  simp [invs_fin]

open PowerSeries
/-- c₂ of the normalized inversion polynomial for an actual nonsingular matrix. -/
theorem matrix_log_second (A : Matrix (Fin n) (Fin n) ℚ) (h : A.det ≠ 0) :
    coeff 2 (logOf (C A.det⁻¹ * (shifted A : PowerSeries ℚ))) =
      (shifted A).coeff 2 / A.det - ((shifted A).coeff 1 / A.det)^2 / 2 := by
  rw [log_second]
  · simp [coeff_C_mul, div_eq_inv_mul]
  · simp [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, shifted_zero, h]

end Cumulant

namespace Cumulant
open Finset Equiv Equiv.Perm Matrix
variable {i j R : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j] [CommRing R]

/-- For two disjoint pin sets, the covariance leaves exactly the crossing permutations. -/
theorem det_connected_pair (A : Matrix i i R) (B : Matrix i j R)
    (C : Matrix j i R) (D : Matrix j j R) :
    (fromBlocks A B C D).det - A.det*D.det =
    ∑ σ : Perm (i ⊕ j) with σ ∉ (sumCongrHom i j).range,
      ((σ.sign : ℤ):R) * ∏ x, (fromBlocks A B C D) (σ x) x := by
  classical
  rw [← det_fromBlocks_zero₂₁ A (0 : Matrix i j R) D, det_apply', det_apply',
    ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases h : σ ∈ (sumCongrHom i j).range
  · obtain ⟨⟨α,β⟩,rfl⟩ := h
    simp [Fintype.prod_sum_type, Equiv.sumCongr_apply]
  · rw [if_pos h]
    obtain ⟨a,ha⟩ : ∃ a, ¬∃ b, Sum.inl b = σ (Sum.inl a) := by
      by_contra! H
      exact h (mem_sumCongrHom_range_of_perm_mapsTo_inl (by
        simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using H))
    rcases hx : σ (.inl a) with y | y
    · exact (ha ⟨y,hx.symm⟩).elim
    · have hz : (∏ x, (fromBlocks A (0 : Matrix i j R) 0 D) (σ x) x) = 0 :=
        prod_eq_zero (mem_univ (.inl a)) (by simp [hx])
      simp [hz]

end Cumulant

namespace Cumulant
open PowerSeries
private theorem geom_log_deriv (R : Type*) [CommRing R] [Algebra ℚ R] :
    derivative R (log R) * (1 + X) = 1 := by
  rw [deriv_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, coeff_succ_mul_X]
    simp [pow_succ]

/-- The integral recurrence F (log F)' = F' before specialising the parameter. -/
theorem log_derivative {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (hf : constantCoeff f = 1) :
    derivative R (logOf f) * f = derivative R f := by
  have h0 : constantCoeff (f-1) = 0 := by simp [hf]
  have hS := HasSubst.of_constantCoeff_zero' h0
  let S := substAlgHom (R := R) hS
  have hgeom := congrArg S (geom_log_deriv R)
  simp only [map_mul, map_add, map_one] at hgeom
  have hx : S X = f-1 := substAlgHom_X hS
  rw [hx, add_sub_cancel] at hgeom
  rw [logOf_eq, derivative_subst hS, map_sub, Derivation.map_one_eq_zero, sub_zero]
  rw [← coe_substAlgHom hS]
  change (S (derivative R (log R)) * derivative R f) * f = _
  rw [mul_right_comm,hgeom,one_mul]

/-- Additivity of every coefficient of the formal logarithm follows by applying coeff. -/
theorem log_product {R : Type*} [CommRing R] [Algebra ℚ R] [IsAddTorsionFree R] (f g : PowerSeries R) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : logOf (f*g) = logOf f + logOf g := by
  have hfg : constantCoeff (f*g) = 1 := by simp [hf,hg]
  apply derivative.ext
  · apply (isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)).mul_right_cancel
    rw [log_derivative _ hfg, map_add, add_mul]
    simp only [Derivation.leibniz, smul_eq_mul]
    linear_combination -g * (log_derivative f hf) - f * (log_derivative g hg)
  · simp [constantCoeff_logOf, hf,hg,hfg]

end Cumulant

namespace Cumulant
open Finset
/-- The second factorial cumulant as covariances on distinct events and the
diagonal contact term. An ordered sum avoids choosing an order on the event type. -/
theorem pair_covariance {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℚ)
    (joint : ι → ι → ℚ) :
    (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else joint i j)/2 - (∑ i ∈ s, p i)^2/2 =
    (∑ i ∈ s, ∑ j ∈ s, if i = j then -(p i)^2 else joint i j - p i*p j)/2 := by
  rw [← sub_div, pow_two, sum_mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · subst j; ring
  · rfl

/-- Connected overlap weights for three determinant components, with labelled slots.
The times that three vertices split as 2+1 or 1+1+1 give the four subtraction terms. -/
theorem connected_three_weight {R : Type*} [CommRing R] (a b c : R) :
    (1-a)*(1-b)*(1-c) - (1-a) - (1-b) - (1-c) + 2 =
      a*b+a*c+b*c-a*b*c := by ring

end Cumulant

namespace Cumulant
open Equiv Finset Matrix PowerSeries
variable {n : ℕ}
noncomputable def eventMoment (A : Matrix (Fin n) (Fin n) ℚ) (T : Finset (MarkedSign.edges n)) : ℚ :=
  (∑ σ : Perm (Fin n), if T ⊆ MarkedSign.invs σ then
      (-1:ℚ)^(MarkedSign.invs σ).card * ∏ i, A i (σ i) else 0) / A.det

theorem event_layer (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (shifted A).coeff k / A.det =
      (-1:ℚ)^k * ∑ T ∈ univ.powersetCard k, eventMoment A T := by
  classical
  unfold eventMoment
  rw [← sum_div, sum_comm, ← mul_div_assoc, mul_sum, shifted_coeff]
  congr 1
  apply sum_congr rfl
  intro σ _
  let S := MarkedSign.invs σ
  have filter_eq : (univ.powersetCard k).filter (fun T => T ⊆ S) = S.powersetCard k := by
    ext T
    simp [mem_powersetCard,and_comm]
  rw [← sum_filter, filter_eq, sum_const, card_powersetCard, nsmul_eq_mul]
  change (-1:ℚ)^(S.card-k) * _ * _ = _ * (_ * ((-1)^S.card * _))
  by_cases h : k ≤ S.card
  · have he : (-1:ℚ)^k * (-1)^S.card = (-1)^(S.card-k) := by
      calc (-1:ℚ)^k * (-1)^S.card = (-1)^((S.card-k)+2*k) := by
             rw [← pow_add]; congr 1; omega
           _ = _ := by simp [pow_add,pow_mul]
    linear_combination - ((S.card.choose k : ℚ) * ∏ i, A i (σ i)) * he
  · have hz : (MarkedSign.invs σ).card.choose k = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
    simp [S,hz]

/-- c₂ as a sum over actual pairs of distinct inversion events of the matrix.
The subtracted square includes the diagonal (the repeated-event correction). -/
theorem matrix_log_second_events (A : Matrix (Fin n) (Fin n) ℚ) (h : A.det ≠ 0) :
    coeff 2 (logOf (C A.det⁻¹ * (shifted A : PowerSeries ℚ))) =
      (∑ T ∈ univ.powersetCard 2, eventMoment A T) -
      (∑ T ∈ univ.powersetCard 1, eventMoment A T)^2 / 2 := by
  rw [matrix_log_second A h,event_layer,event_layer]
  ring

end Cumulant

namespace Cumulant
open PowerSeries Finset Matrix
theorem log_third (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    coeff 3 (logOf f) = coeff 3 f - coeff 1 f * coeff 2 f + (coeff 1 f)^3/3 := by
  have h₀ : constantCoeff (f-1) = 0 := by simp [hf]
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr h₀
  have h1 : coeff 1 f = constantCoeff g := by
    simpa [coeff_zero_eq_constantCoeff] using congrArg (coeff 1) hg
  have h2 : coeff 2 f = coeff 1 g := by simpa using congrArg (coeff 2) hg
  have h3 : coeff 3 f = coeff 2 g := by simpa using congrArg (coeff 3) hg
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' h₀),
      finsum_eq_sum_of_support_subset (s := range 4) _ ?_]
  · rw [hg,h1,h2,h3]
    norm_num [sum_range_succ,coeff_log,mul_pow,coeff_X_pow_mul',coeff_zero_eq_constantCoeff,
      Algebra.smul_def,pow_succ,coeff_mul,Finset.Nat.antidiagonal_succ]
    ring
  · intro n hn
    by_contra! h
    have hn' : ¬ n ≤ 3 := by
      have hh : 4 ≤ n := by simpa using h
      omega
    exact hn (by simp [hg,mul_pow,coeff_X_pow_mul',hn'])

/-- D with values in rational power series normalized by its value at u=0. -/
noncomputable def normalized {i : Type*} [Fintype i] [DecidableEq i]
    (r : i → i → Bool) (A : Matrix i i ℚ) : PowerSeries ℚ :=
  C (D (-1) r A)⁻¹ * D (X-1) r (A.map C)

theorem normalized_constant {i : Type*} [Fintype i] [DecidableEq i]
    (r : i → i → Bool) (A : Matrix i i ℚ) (h : D (-1) r A ≠ 0) :
    constantCoeff (normalized r A) = 1 := by
  classical
  simp [normalized,D,map_sum,map_prod,map_pow] at h ⊢
  exact inv_mul_cancel₀ h

theorem block_cumulant {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (r : i → i → Bool) (s : j → j → Bool) (A : Matrix i i ℚ) (B : Matrix j j ℚ)
    (hA : D (-1) r A ≠ 0) (hB : D (-1) s B ≠ 0) (k : ℕ) :
    coeff k (logOf (normalized (blockOrder r s) (fromBlocks A 0 0 B))) =
        coeff k (logOf (normalized r A)) + coeff k (logOf (normalized s B)) := by
  have hb : (fromBlocks A 0 0 B).map (C : ℚ →+* PowerSeries ℚ) =
      fromBlocks (A.map C) 0 0 (B.map C) := by
    ext x y; cases x <;> cases y <;> simp
  have hh : normalized (blockOrder r s) (fromBlocks A 0 0 B) =
      normalized r A * normalized s B := by
    simp only [normalized,hb,D_block,_root_.mul_inv_rev,map_mul]
    ring
  rw [hh, log_product _ _ (normalized_constant r A hA) (normalized_constant s B hB),map_add]

end Cumulant

namespace Cumulant
open PowerSeries
/-- This is a composition in Q[[u]] and does not invoke convergence in Q₂. -/
theorem formal_exp_log (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    (exp ℚ).subst (logOf f) = f := by
  let z : PowerSeries ℚ := (exp ℚ).subst (logOf f)
  have h₀ := constantCoeff_logOf hf
  have hS := HasSubst.of_constantCoeff_zero' h₀
  have hZ : derivative ℚ z = z * derivative ℚ (logOf f) := by
    rw [show z = _ from rfl, derivative_subst hS, derivative_exp]
  have hz₀ : constantCoeff z = 1 := by
    have ha : MvPowerSeries.constantCoeff (σ := Unit) (((exp ℚ)-1).subst (logOf f)) = 0 :=
      constantCoeff_subst_eq_zero (by rw [← constantCoeff_eq]; exact h₀) _ (by simp)
    rw [← coe_substAlgHom hS, map_sub, map_one, coe_substAlgHom hS] at ha
    change constantCoeff (z - 1) = 0 at ha
    exact sub_eq_zero.mp (by simpa using ha)
  have hI := PowerSeries.mul_inv_cancel f (by simp [hf])
  have hU : IsUnit f := isUnit_iff_constantCoeff.mpr (by simp [hf])
  have q1 : z*f⁻¹ = 1 := by
    apply derivative.ext
    · apply hU.mul_right_cancel
      rw [Derivation.leibniz, derivative_inv', hZ, Derivation.map_one_eq_zero]
      simp only [smul_eq_mul,zero_mul]
      have hL := log_derivative f hf
      calc _ = z * f⁻¹ * (derivative ℚ (logOf f) * f - derivative ℚ f * (f*f⁻¹)) := by ring
           _ = 0 := by rw [hL,hI]; ring
    · simp [hz₀,hf,constantCoeff_inv]
  calc z = (z*f⁻¹)*f := by rw [mul_assoc,mul_comm f⁻¹ f,hI,mul_one]
       _ = f := by rw [q1,one_mul]

end Cumulant

namespace Cumulant
open PowerSeries

private theorem deriv_rescale (b : ℚ) (f : PowerSeries ℚ) :
    derivative ℚ (rescale b f) = C b * rescale b (derivative ℚ f) := by
  ext n
  simp [coeff_derivative,coeff_rescale,coeff_C_mul,pow_succ]
  ring

/-- Given an integral lift of F(bu), the denominator of c_k divides k b^k
when b is integral. The conclusion also makes sense for rational b. -/
theorem log_denominator (f : PowerSeries ℚ) (hf : constantCoeff f = 1)
    (b : ℚ) (G : PowerSeries ℤ) (hG : map (Int.castRingHom ℚ) G = rescale b f) (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = b^(n+1) * ((n+1:ℕ):ℚ) * coeff (n+1) (logOf f) := by
  let m := map (Int.castRingHom ℚ)
  have h0 := congrArg (coeff 0) hG
  simp [coeff_map,coeff_rescale,coeff_zero_eq_constantCoeff,hf] at h0
  obtain ⟨v,hv⟩ : IsUnit G := isUnit_iff_constantCoeff.mpr (by simp [h0])
  let Z : PowerSeries ℤ := derivative ℤ G * ↑v⁻¹
  have hZ : Z * G = derivative ℤ G := by simp [Z,← hv,mul_assoc]
  have hd : m (derivative ℤ G) = derivative ℚ (m G) := by
    ext n
    simp [m,coeff_map,coeff_derivative]
  have hu : IsUnit (rescale b f) :=
    (isUnit_iff_constantCoeff.mpr (by simp [hf]) : IsUnit f).map (rescale b)
  have eq : m Z = C b * rescale b (derivative ℚ (logOf f)) := by
    apply hu.mul_right_cancel
    calc m Z * rescale b f = m (Z * G) := by rw [← hG]; exact (map_mul m _ _).symm
         _ = derivative ℚ (rescale b f) := by rw [hZ,hd]; exact congrArg _ hG
         _ = C b * rescale b (derivative ℚ (logOf f) * f) := by rw [log_derivative f hf,deriv_rescale]
         _ = _ := by rw [map_mul,mul_assoc]
  use coeff n Z
  have hc := congrArg (coeff n) eq
  simp only [m,coeff_map,Int.coe_castRingHom,coeff_C_mul,coeff_rescale,coeff_derivative] at hc
  rw [hc, pow_succ, Nat.cast_succ]
  ring

end Cumulant

namespace Cumulant
open PowerSeries Finset Equiv Matrix

/-- For the cumulants of an integer matrix, k (det A)^k c_k is an integer
for every k ≥ 1, including at bad primes of k. -/
theorem matrix_log_denominator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (h : A.det ≠ 0) (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (A.det : ℚ)^(n+1) * ((n+1:ℕ):ℚ) *
      coeff (n+1) (logOf (C (A.det : ℚ)⁻¹ *
        (shifted (A.map (Int.castRingHom ℚ)) : PowerSeries ℚ))) := by
  let B := A.map (Int.castRingHom ℚ)
  let f := C (A.det : ℚ)⁻¹ * (shifted B : PowerSeries ℚ)
  let L (j : ℕ) : ℤ := ∑ σ : Perm (Fin N),
    (-1:ℤ)^((MarkedSign.invs σ).card-j) * ((MarkedSign.invs σ).card.choose j : ℤ) *
       ∏ i, A i (σ i)
  have hL (j : ℕ) : (L j : ℚ) = (shifted B).coeff j := by
    simp [L,B,shifted_coeff,Matrix.map_apply]
  have hd : (A.det : ℚ) = B.det := (Int.castRingHom ℚ).map_det A
  have hn : (A.det : ℚ) ≠ 0 := by exact_mod_cast h
  have hf : constantCoeff f = 1 := by
    simp [f, ← coeff_zero_eq_constantCoeff_apply,coeff_C_mul,shifted_zero,← hd,hn]
  let G : PowerSeries ℤ := mk fun j => match j with
    | 0 => 1
    | i+1 => A.det^i * L (i+1)
  apply log_denominator f hf (A.det : ℚ) G _ n
  ext j
  rw [coeff_map,coeff_rescale]
  cases j with
  | zero => simp [G,coeff_mk,coeff_zero_eq_constantCoeff,hf]
  | succ j =>
     simp only [G,coeff_mk,Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,hL,f,
       coeff_C_mul,Polynomial.coeff_coe,pow_succ]
     field_simp [hn]

end Cumulant

namespace Cumulant
open PowerSeries
/-- The first K-1 cumulants determine all coefficients through degree K-1
by exponentiating in the truncated *formal* variable. -/
theorem truncated_exp_log (f : PowerSeries ℚ) (hf : constantCoeff f = 1) (K : ℕ) :
    trunc K ((exp ℚ).subst ((trunc K (logOf f) : Polynomial ℚ) : PowerSeries ℚ)) = trunc K f := by
  let L := logOf f
  let T : PowerSeries ℚ := trunc K L
  have h0 : constantCoeff L = 0 := constantCoeff_logOf hf
  have ht : constantCoeff T = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [T,Polynomial.coeff_coe,coeff_trunc,coeff_zero_eq_constantCoeff,h0]
  have hd : (X : PowerSeries ℚ)^K ∣ T-L := X_pow_dvd_iff.mpr (fun n hn => by
    rw [map_sub,show coeff n T = coeff n L from coeff_coe_trunc_of_lt hn,sub_self])
  have eq (n : ℕ) (hn : n < K) :
      coeff n ((exp ℚ).subst T) = coeff n ((exp ℚ).subst L) := by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ht),
        coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
    apply finsum_congr
    intro i
    have hp := (X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow T L i))) n hn
    rw [map_sub,sub_eq_zero] at hp
    rw [hp]
  ext n
  rw [coeff_trunc,coeff_trunc]
  split_ifs with hn
  · exact (eq n hn).trans (congrArg (coeff n) (formal_exp_log f hf))
  · rfl

end Cumulant
