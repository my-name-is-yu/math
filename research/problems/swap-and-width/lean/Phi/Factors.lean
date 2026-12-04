import Phi.Seed

namespace SwapBound
open Matrix Finset

/-- Store exactly one pair of columns per dimension of the image. -/
theorem rank_factor {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℚ) :
    ∃ (L : Matrix I (Fin M.rank) ℚ) (R : Matrix (Fin M.rank) I ℚ), M = L * R := by
  classical
  let b := Pi.basisFun ℚ I
  let f := M.toLin b b
  let mid := Module.finBasisOfFinrankEq ℚ (LinearMap.range f) (M.rank_eq_finrank_range_toLin b b).symm
  refine ⟨LinearMap.toMatrix mid b (LinearMap.range f).subtype,
    LinearMap.toMatrix b mid f.rangeRestrict, ?_⟩
  rw [← LinearMap.toMatrix_comp]
  change M = LinearMap.toMatrix b b f
  exact (LinearMap.toMatrix_toLin b b M).symm

/-- Simultaneously clear both sides of every seed factor using one positive denominator. -/
theorem clear_finite {I : Type} [Fintype I] (f : I → ℚ) :
    ∃ (D : ℕ) (a : I → ℤ), 0 < D ∧ ∀ i, (a i : ℚ) = D * f i := by
  classical
  let D := ∏ i, (f i).den
  have hD : 0 < D := prod_pos fun i _ => (f i).den_pos
  have dvd (i) : (f i).den ∣ D := dvd_prod_of_mem (fun j => (f j).den) (mem_univ i)
  choose k hk using dvd
  refine ⟨D, fun i => (k i : ℤ) * (f i).num, hD, fun i => ?_⟩
  rw [hk i]
  push_cast
  have h := Rat.num_div_den (f i)
  field_simp at h
  linear_combination (k i : ℚ) * h

theorem factors_at_width {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℚ)
    {k : ℕ} (hk : M.rank ≤ k) :
    ∃ (L : I → Fin k → ℚ) (R : I → Fin k → ℚ), ∀ i j, M i j = ∑ t, L i t * R j t := by
  classical
  obtain ⟨L,R,h⟩ := rank_factor M
  let e := Fin.castLEEmb hk
  refine ⟨fun i => Function.extend e (L i) 0, fun j => Function.extend e (fun t => R t j) 0, ?_⟩
  intro i j
  have HH := congrArg (fun N : Matrix I I ℚ => N i j) h
  change M i j = ∑ t, L i t * R t j at HH
  rw [HH]
  apply Fintype.sum_of_injective e e.injective
  · intro t ht
    simp [Function.extend_apply' _ _ _ ht]
  · intro t
    simp [e.injective.extend_apply]


/-- Explicit rational factors, including zero padding to exactly 2^width columns. -/
def RationalFactors {q} (A : Tensor q) (r t : ℕ) : Prop :=
  (∃ (L R : Pair q → Fin (2^r) → ℚ), ∀ x y u v, A x y u v = ∑ k, L (x,y) k * R (u,v) k) ∧
  (∃ (L R : Pair q → Fin (2^t) → ℚ), ∀ x y u v, A x y u v = ∑ k, L (x,u) k * R (y,v) k)

theorem strict_seed_factors {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A)
    (strict : cost A < (b:ℝ)^Real.sqrt 2) :
    ∃ (ρ : ℝ) (c : ℕ), 1/2 ≤ ρ ∧ ρ < 1/Real.sqrt 2 ∧ ∀ lam : ℕ, 1 ≤ lam →
      ∃ (m : ℕ) (C : Fin m → Tensor (2^lam)) (r t : Fin m → ℕ), Represents C ∧
        m ≤ (2*lam)^c ∧ ∀ i, RationalFactors (C i) (r i) (t i) ∧
          ((r i + t i : ℕ) : ℝ) ≤ 4*ρ*lam + c * Real.logb 2 (2*lam) := by
  obtain ⟨ρ,c,hρ,hs,all⟩ := strict_seed_algebraic hb H strict
  refine ⟨ρ,c,hρ,hs,fun lam hl => ?_⟩
  obtain ⟨m,C,r,t,eqn,card,bounds⟩ := all lam hl
  refine ⟨m,C,r,t,eqn,card,fun i => ?_⟩
  obtain ⟨hr,ht,cap⟩ := bounds i
  obtain ⟨L,R,roweq⟩ := factors_at_width _ hr
  obtain ⟨U,V,coleq⟩ := factors_at_width _ ht
  exact ⟨⟨⟨L,R,fun x y u v => roweq (x,y) (u,v)⟩,
    ⟨U,V,fun x y u v => coleq (x,u) (y,v)⟩⟩,cap⟩

/-- Hardcode one positive clearing factor for all seed terms, both cuts and both sides. -/
theorem integer_seed {b J} (A : Fin J → Tensor b) :
    let cut := fun (j : Fin J) (tr : Bool) => if tr then col (A j) else row (A j)
    ∃ (D : ℕ) (f : (j : Fin J) → (tr : Bool) → Bool → Pair b → Fin (cut j tr).rank → ℤ),
      0 < D ∧ ∀ j tr x y, ((D:ℚ)^2 * cut j tr x y) =
        ∑ k, (f j tr false x k : ℚ) * (f j tr true y k : ℚ) := by
  intro cut
  classical
  choose L R eqn using fun j tr => rank_factor (cut j tr)
  let Idx := (j : Fin J) × (tr : Bool) × Bool × Pair b × Fin (cut j tr).rank
  let val : Idx → ℚ := fun ⟨j,tr,side,x,k⟩ => if side then R j tr k x else L j tr x k
  obtain ⟨D,g,hD,hg⟩ := clear_finite val
  refine ⟨D,fun j tr side x k => g ⟨j,tr,side,x,k⟩,hD,?_⟩
  intro j tr x y
  have E := congrArg (fun M : Matrix (Pair b) (Pair b) ℚ => M x y) (eqn j tr)
  change cut j tr x y = ∑ k, L j tr x k * R j tr k y at E
  rw [E,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hg,hg]
  simp [val]
  ring

end SwapBound
