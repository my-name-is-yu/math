import BinaryProper
open scoped BigOperators Polynomial Multiplicative
open Polynomial Matrix
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K A J I : Type*} [Field K] [CommRing A] [Algebra (RatFunc K) A]
    [Fintype J] [DecidableEq J] [Fintype I]
local notation "F" => RatFunc K
local notation "v∞" => FunctionField.inftyValuation K

def boundedCoordinates (b : Basis J F A) (x : A) := ∀ i, v∞ (b.equivFun x i)≤1

/-- Multiplication by x preserves the coordinate lattice at infinity. -/
def boundedMultiplier (b : Basis J F A) (x : A) := ∀ i j, v∞ (Algebra.leftMulMatrix b x i j)≤1

private theorem bounded_one (b : Basis J F A) : boundedMultiplier b 1 := by
  intro i j
  simp only [map_one,Matrix.one_apply]
  split <;> simp only [map_one,map_zero,le_refl,zero_le_one]

private theorem multiplier_mul (b : Basis J F A) {x y : A}
    (hx : boundedMultiplier b x) (hy : boundedMultiplier b y) : boundedMultiplier b (x*y) := by
  intro i j
  rw [map_mul,Matrix.mul_apply]
  apply v∞.map_sum_le
  intro k _
  rw [map_mul]
  simpa using mul_le_mul' (hx i k) (hy k j)

private theorem bounded_apply (b : Basis J F A) {x y : A}
    (hx : boundedMultiplier b x) (hy : boundedCoordinates b y) : boundedCoordinates b (x*y) := by
  intro i
  change v∞ (b.repr (x*y) i)≤1
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  apply v∞.map_sum_le
  intro j _
  rw [map_mul]
  simpa using mul_le_mul' (hx i j) (hy j)

private theorem bounded_powers (b : Basis J F A) {z : I → A} (reg : ∀ i, boundedMultiplier b (z i))
    (j : I → ℕ) : boundedMultiplier b (∏ i,z i^j i) := by
  classical
  apply Finset.prod_induction (fun i => z i^j i) (boundedMultiplier b) (fun _ _ => multiplier_mul b) (bounded_one b)
  intro i _
  induction j i with
  | zero => simpa using bounded_one b
  | succ k ih => rw [pow_succ];exact multiplier_mul b ih (reg i)

/-- Sandwich the observation between two middle powers. The moment row on
    one side and the basis vector on the other are bounded. The reversed
    exponents are nonnegative throughout the original degree rectangle. -/
theorem degree_box_response (b : Basis J F A) (z inv : I → A)
    (units : ∀ i, z i*inv i=1) (invreg : ∀ i,boundedMultiplier b (inv i))
    (n δ j : I → ℕ) (inside : ∀ i,j i≤2*n i+δ i)
    (ell y : A) (e : K) (he : e≠0) (row : A →ₗ[F] F)
    (mid : boundedCoordinates b (∏ i,z i^n i))
    (left : ∀ k, v∞ (row ((∏ i,z i^n i)*b k))≤1)
    (ellreg : boundedMultiplier b (ell * ∏ i, inv i^δ i))
    (equation : (ell-algebraMap F A (RatFunc.C e*RatFunc.X)*∏ i,z i^δ i)*y=∏ i,z i^j i) :
    v∞ (row y)<1 := by
  classical
  let Z (k : I → ℕ) := ∏ i,z i^k i
  let V (k : I → ℕ) := ∏ i,inv i^k i
  have cancel (k : I → ℕ) : Z k*V k=1 := by
    simp only [Z,V,← Finset.prod_mul_distrib,← mul_pow,units,one_pow,Finset.prod_const_one]
  let r (i : I) := 2*n i+δ i-j i
  let c := RatFunc.C e*RatFunc.X
  let u := V n*y
  have id : (ell*V δ - algebraMap F A c)*u = V r*Z n := by
    have all : V δ*V n*Z j=V r*Z n := by
      simp only [V,Z,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have k (a : ℕ) : z i^a*inv i^a=1 := by rw [← mul_pow,units,one_pow]
      have ee : r i+j i=δ i+n i+n i := by dsimp [r];have := inside i;omega
      calc
        inv i^δ i*inv i^n i*z i^j i =
          inv i^(δ i+n i+n i)*z i^j i*z i^n i := by
            rw [pow_add,pow_add];linear_combination -(inv i^δ i*inv i^n i*z i^j i)*(k (n i))
        _ = inv i^r i*z i^n i := by
            rw [← ee,pow_add];linear_combination inv i^r i*z i^n i*(k (j i))
    change (ell-algebraMap F A c*Z δ)*y=Z j at equation
    dsimp only [u]
    linear_combination V δ*V n*equation + all + (algebraMap F A c*y*V n)*(cancel δ)
  let M := Algebra.leftMulMatrix b (ell*V δ)
  let U := b.equivFun u
  have response (i : J) : c*U i=M.mulVec U i-b.equivFun (V r*Z n) i := by
    have h : c • u=(ell*V δ)*u-(V r*Z n) := by rw [Algebra.smul_def];linear_combination -id
    change c*b.repr u i=(Algebra.leftMulMatrix b (ell*V δ)).mulVec (b.repr u) i - _
    rw [Algebra.leftMulMatrix_mulVec_repr]
    simpa using congrFun (congrArg b.equivFun h) i
  have large : 1<v∞ c := by
    change 1<v∞ (RatFunc.C e*RatFunc.X)
    rw [map_mul,FunctionField.inftyValuation_apply,FunctionField.inftyValuation_apply,
      FunctionField.inftyValuation.C _ he,FunctionField.inftyValuation.X]
    norm_num
    exact (by decide : (0 : ℤ)<1)
  have small := proper_response (M := M) ellreg large
    (bounded_apply b (bounded_powers b invreg r) mid) response
  have yz : y=Z n*u := by dsimp [u];rw [← mul_assoc,cancel,one_mul]
  rw [yz,← b.sum_repr u,Finset.mul_sum,map_sum]
  apply v∞.map_sum_lt one_ne_zero
  intro k _
  rw [mul_smul_comm,map_smul,smul_eq_mul,map_mul]
  exact (mul_le_mul_left' (left k) _).trans_lt (by simpa using small k)

#print axioms degree_box_response
end
end WTensor.BinaryCover
