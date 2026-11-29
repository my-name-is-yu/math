import BinarySheets

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Count roots after reducing an integer exponent modulo n. This avoids
    choosing a primitive root compatibly across different blocks. -/
theorem dvd_of_all_rotations {n : ℕ} (hn : 0<n) (k : ℤ)
    (h : ∀ z : K, z^n=1 → z^k=1) : (n : ℤ) ∣ k := by
  classical
  by_contra no
  let r := (k % (n : ℤ)).toNat
  have hr : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small : r<n := by
    have := Int.emod_lt_of_pos k (show 0<(n : ℤ) by omega)
    omega
  have pos : 0<r := by
    have := mt Int.dvd_of_emod_eq_zero no
    omega
  have lift (z : rotations K n) : z.val^r=1 := by
    have zn : z.val ≠ 0 := fun e => by simpa [e,zero_pow hn.ne'] using rotation_pow z
    have eq := h z.val (rotation_pow z)
    have ksplit : k=(r : ℤ)+n*(k/n) := by rw [hr,Int.emod_add_ediv]
    rw [ksplit,zpow_add₀ zn,zpow_mul] at eq
    simp only [zpow_natCast,rotation_pow,one_zpow,mul_one] at eq
    exact eq
  have nonzero : (X^r-C (1:K) : K[X]) ≠ 0 := by
    intro e; have eq := congrArg natDegree e
    rw [natDegree_X_pow_sub_C,natDegree_zero] at eq; omega
  let f (z : rotations K n) : rotations K r :=
    ⟨z.val,(mem_rootSet_of_ne nonzero).mpr (by simp [lift])⟩
  have bound := Fintype.card_le_of_injective f (fun x y e => Subtype.ext
    (congrArg (fun s : rotations K r => s.val) e))
  rw [rotations_card hn,rotations_card pos] at bound
  omega

omit [IsAlgClosed K] [CharZero K] in
private theorem prod_zpowers {J : Type*} [Fintype J] {z : K} (hn : z ≠ 0) (u : J → ℤ) :
    ∏ i, z^(u i) = z^(∑ i, u i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add₀ hn]

/-- The torus translations which preserve every nonzero monomial fiber. -/
def Preserves {J : Type*} [Fintype J] (j₀ : J) (c : ℕ) (δ : J → ℕ) (h : J → K) : Prop :=
  (∀ i, h i ^c = h j₀ ^c) ∧ h j₀ ^c * ∏ i, h i ^ δ i = 1

/-- A trivial character on all fiber translations comes from the defining
    equations. No smoothness or distinctness of projected t values is assumed. -/
theorem character_congruences {J : Type*} [Fintype J] (j₀ : J) {c : ℕ} (hc : 0<c)
    (δ : J → ℕ) (u : J → ℤ)
    (triv : ∀ h : J → K, Preserves j₀ c δ h → ∏ i, h i ^ u i = 1) :
    ∃ k : ℤ, ∑ i, u i = (c+∑ i, δ i : ℕ)*k ∧
      ∀ i, (c : ℤ) ∣ u i - (δ i : ℤ)*k := by
  classical
  let D := c + ∑ i, δ i
  have dp : 0<D := by dsimp [D]; omega
  have div := dvd_of_all_rotations (K := K) dp (∑ i,u i) (by
    intro z hz
    have zn : z ≠ 0 := fun eq => by simp [eq,zero_pow dp.ne'] at hz
    rw [← prod_zpowers zn]
    exact triv (fun _ => z) ⟨fun _ => rfl, by
      rw [Finset.prod_pow_eq_pow_sum,← pow_add]; exact hz⟩)
  obtain ⟨k,hk⟩ := div
  refine ⟨k,hk,fun j => dvd_of_all_rotations (K := K) hc _ ?_⟩
  intro z hz
  have zn : z ≠ 0 := fun eq => by simp [eq,zero_pow hc.ne'] at hz
  let ξ (i : J) : K := if i=j then z else 1
  have rot (i : J) : ξ i^c=1 := by by_cases hi : i=j <;> simp [ξ,hi,hz]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^δ j)⁻¹ dp
  have sn : s ≠ 0 := by
    intro eq; rw [eq,zero_pow dp.ne'] at hs
    exact inv_ne_zero (pow_ne_zero _ zn) hs.symm
  have sole (v : J → ℤ) : ∏ i, ξ i ^ v i = z^v j := by
    rw [Fintype.prod_eq_single j (fun i hi => by simp [ξ,hi])]
    simp [ξ]
  have pre : Preserves j₀ c δ (fun i => ξ i * s) := by
    constructor
    · intro i; simp [mul_pow,rot]
    · simp only [mul_pow,rot,one_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      have b : ∏ i, ξ i ^ δ i = z^δ j := by simpa only [zpow_natCast] using sole (fun i => (δ i : ℤ))
      rw [b,mul_left_comm,← pow_add,hs, mul_inv_cancel₀ (pow_ne_zero _ zn)]
  have ht := triv _ pre
  simp only [mul_zpow,Finset.prod_mul_distrib,sole,prod_zpowers sn,hk,zpow_mul,zpow_natCast,hs] at ht
  rw [zpow_sub₀ zn, zpow_mul,zpow_natCast]
  simpa [div_eq_mul_inv] using ht

/-- In the binary degree box the preceding congruences have only the zero
    character at the target weight. This integer statement has no field input. -/
theorem no_alias {J : Type*} [Fintype J] {c : ℕ} (hc : 0<c) (δ : J → ℕ) (u : J → ℤ)
    (lo : ∀ i, -(c : ℤ)<u i) (hi : ∀ i, u i < (c : ℤ)+δ i)
    (k : ℤ) (total : ∑ i, u i = (c+∑ i, δ i : ℕ)*k)
    (cong : ∀ i, (c : ℤ) ∣ u i - (δ i : ℤ)*k) : ∀ i, u i=0 := by
  classical
  choose v hv using cong
  have hv' (i : J) : u i = (δ i : ℤ)*k+c*v i := by linarith [hv i]
  have sums : ∑ i, v i = k := by
    simp_rw [hv'] at total
    push_cast at total
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at total
    have eq : (c : ℤ) * (∑ i, v i) = c*k := by linarith [add_mul (c : ℤ) (∑ i, (δ i : ℤ)) k]
    exact mul_left_cancel₀ (by exact_mod_cast hc.ne' : (c : ℤ) ≠ 0) eq
  have kn : ¬ k<0 := by
    intro h
    have nonneg (i : J) : 0 ≤ v i := by
      by_contra! n
      have d := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (δ i) : (0:ℤ) ≤ δ i) (le_of_lt h)
      have b := mul_le_mul_of_nonneg_left (show v i ≤ -1 by omega) (Nat.cast_nonneg c : (0:ℤ) ≤ c)
      linarith [lo i,hv' i]
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nonneg i)
    omega
  have kp : ¬ 0<k := by
    intro h
    have nonpos (i : J) : v i ≤ 0 := by
      by_contra! n
      have d := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Nat.cast_nonneg (δ i) : (0:ℤ) ≤ δ i)
      have b := mul_le_mul_of_nonneg_left (show 1 ≤ v i by omega) (Nat.cast_nonneg c : (0:ℤ) ≤ c)
      linarith [hi i,hv' i]
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nonpos i)
    omega
  have kz : k=0 := by omega
  rw [kz] at hv' sums
  simp only [mul_zero,zero_add] at hv'
  have nonneg (i : J) : 0≤v i := by
    by_contra! n
    have b := mul_le_mul_of_nonneg_left (show v i ≤ -1 by omega) (Nat.cast_nonneg c : (0:ℤ) ≤ c)
    linarith [lo i,hv' i]
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp sums i (Finset.mem_univ i)
  simp [hv',this]

omit [IsAlgClosed K] [CharZero K] in
/-- A character with nonzero finite sum is trivial on every translation of
    the support. The support is indexed by points, never by their projection. -/
private theorem trivial_of_sum_ne_zero {J S : Type*} [Fintype J] [Fintype S]
    (pts : S → J → K) (inj : Function.Injective pts) (u : J → ℤ)
    (hs : (∑ s, ∏ i, pts s i ^ u i) ≠ 0) (h : J → K) (hn : ∀ i, h i ≠ 0)
    (acts : ∀ s, ∃ t, pts t = fun i => h i * pts s i) : ∏ i, h i ^ u i = 1 := by
  classical
  choose shift move using acts
  have si : Function.Injective shift := by
    intro s t e
    apply inj
    funext i
    exact mul_left_cancel₀ (hn i) ((congrFun (move s) i).symm.trans
      (e ▸ congrFun (move t) i))
  let perm := Equiv.ofBijective shift ⟨si,Finite.surjective_of_injective si⟩
  let F (s : S) := ∏ i, pts s i ^ u i
  have moved (s : S) : F (perm s) = (∏ i, h i ^ u i)* F s := by
    change (∏ i, pts (shift s) i ^ u i) = _
    simp only [move,mul_zpow,Finset.prod_mul_distrib,F]
  have eq := Fintype.sum_equiv perm (fun s => (∏ i, h i ^ u i)*F s) F (fun s => (moved s).symm)
  rw [← Finset.mul_sum] at eq
  exact mul_right_cancel₀ hs (eq.trans (one_mul _).symm)

/-- One explicit weight for every node simultaneously recovers every entry
    of the product of Dicke forms with the same smaller exponent c-1.
    The character argument also covers any number of identical factors. -/
theorem repeated_monomial_weights {I : Type*} [Fintype I] {c : ℕ} (hc : 0<c)
    (δ : Option I → ℕ) :
    let N := (c+∑ i, δ i)*c^Fintype.card I
    ∃ (pts : Fin N → Option I → K) (w : Fin N → K),
      Function.Injective pts ∧ ∀ j : Option I → ℕ, (∀ i, j i ≤ 2*(c-1)+δ i) →
        (∑ s, w s * ∏ i, pts s i ^ j i) = if (∀ i, j i = c-1) then 1 else 0 := by
  classical
  let N := (c+∑ i, δ i)*c^Fintype.card I
  have Nn : (N : K) ≠ 0 := by
    have h : 0<N := Nat.mul_pos (by omega) (pow_pos hc _)
    exact_mod_cast h.ne'
  obtain ⟨bad,good⟩ := repeated_cyclic_points (K := K) hc δ (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp)
  obtain ⟨a,ha⟩ := Infinite.exists_not_mem_finset (insert 0 bad)
  have an : a ≠ 0 := fun h => ha (Finset.mem_insert.mpr (.inl h))
  obtain ⟨pts,inj,hpts⟩ := good a (fun h => ha (Finset.mem_insert_of_mem h))
  have rule (v : Option I → K) : (∃ s, pts s=v) ↔
      (∀ i, v i ^c=v none ^c) ∧ v none^c*(∏ i, v i^δ i)+a=0 := by simpa using hpts v
  have support (s : Fin N) := (rule (pts s)).mp ⟨s,rfl⟩
  have nz (s : Fin N) (i : Option I) : pts s i ≠ 0 := by
    intro eq
    have h := (support s).1 i
    rw [eq,zero_pow hc.ne'] at h
    have e := (support s).2
    rw [← h,zero_mul,zero_add] at e
    exact an e
  let w (s : Fin N) := (N : K)⁻¹ * ∏ i, pts s i ^ (-((c-1 : ℕ) : ℤ))
  refine ⟨pts,w,inj,fun j hj => ?_⟩
  let u (i : Option I) := (j i : ℤ) - (c-1 : ℕ)
  have weighted (s : Fin N) : w s * ∏ i, pts s i ^ j i = (N : K)⁻¹ * ∏ i, pts s i ^ u i := by
    dsimp only [w]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show u i = (-((c-1 : ℕ) : ℤ))+(j i : ℤ) by dsimp [u];ring,
      zpow_add₀ (nz s i),zpow_natCast]
  simp_rw [weighted,← Finset.mul_sum]
  split_ifs with same
  · have zero (i : Option I) : u i=0 := by simp [u,same i]
    simp only [zero,zpow_zero,Finset.prod_const_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ Nn
  · suffices hz : (∑ s, ∏ i, pts s i ^ u i) = 0 by rw [hz,mul_zero]
    apply Classical.byContradiction
    intro ne
    have tr (h : Option I → K) (pr : Preserves none c δ h) : ∏ i, h i ^ u i=1 := by
      have hn (i : Option I) : h i ≠ 0 := by
        intro eq
        have e := pr.1 i
        rw [eq,zero_pow hc.ne'] at e
        have m := pr.2
        rw [← e,zero_mul] at m
        exact zero_ne_one m
      apply trivial_of_sum_ne_zero pts inj u ne h hn
      intro s
      apply (rule _).mpr
      constructor
      · intro i; simp only [mul_pow,pr.1 i,(support s).1 i]
      · simp only [mul_pow,Finset.prod_mul_distrib]
        calc
          _ = (h none ^c * ∏ i, h i ^ δ i) * (pts s none^c * ∏ i,pts s i ^ δ i)+a := by ring
          _ = 0 := by rw [pr.2,one_mul];exact (support s).2
    obtain ⟨k,h₁,h₂⟩ := character_congruences none hc δ u tr
    have all := no_alias hc δ u (fun i => by dsimp [u];omega)
      (fun i => by have := hj i; dsimp [u];omega) k h₁ h₂
    exact same (fun i => by have := all i;dsimp [u] at this;omega)

#print axioms repeated_monomial_weights

#print axioms character_congruences
#print axioms no_alias
end
end WTensor.BinaryCover
