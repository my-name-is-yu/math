import BinaryNorm
import Mathlib.NumberTheory.FunctionField

open scoped BigOperators Polynomial Multiplicative
open Polynomial Matrix
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K J : Type*} [Field K] [Fintype J]
local notation "F" => RatFunc K
local notation "v∞" => FunctionField.inftyValuation K

private theorem at_const (a : K) : v∞ (RatFunc.C a) ≤ 1 := by
  by_cases h : a=0
  · rw [h,map_zero,map_zero];exact zero_le_one
  · simp [h]

private theorem at_poly {p : K[X]} (h : v∞ (algebraMap K[X] F p)<1) : p=0 := by
  by_contra hn
  rw [FunctionField.inftyValuation_apply, FunctionField.inftyValuation.polynomial _ hn] at h
  change (↑(Multiplicative.ofAdd (p.natDegree : ℤ)) : ℤₘ₀) <
    (↑(Multiplicative.ofAdd (0 : ℤ)) : ℤₘ₀) at h
  have hh := WithZero.coe_lt_coe.mp h
  change (p.natDegree : ℤ)<0 at hh
  omega

private theorem large_parameter {e : K} (he : e≠0) : 1<v∞ (RatFunc.C e*RatFunc.X) := by
  rw [map_mul,FunctionField.inftyValuation_apply,FunctionField.inftyValuation_apply,
    FunctionField.inftyValuation.C _ he,FunctionField.inftyValuation.X]
  change (↑(Multiplicative.ofAdd (0 : ℤ)) : ℤₘ₀)<_
  norm_num
  exact (by decide : (0 : ℤ) < 1)

/-- For a matrix regular at infinity and α of positive degree, solving
    (M-αI)u=b for bounded b forces every entry of u to vanish at infinity.
    The maximal entry argument works with repeated eigenvalues. -/
theorem proper_response {M : Matrix J J F} {a : F} {u b : J → F}
    (regular : ∀ i j, v∞ (M i j)≤1) (large : 1<v∞ a)
    (bounded : ∀ i, v∞ (b i)≤1)
    (response : ∀ i, a*u i=M.mulVec u i-b i) : ∀ i, v∞ (u i)<1 := by
  classical
  intro i
  by_contra! hi
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ (fun j => v∞ (u j)) ⟨i,Finset.mem_univ _⟩
  have lk := top i (Finset.mem_univ _)
  have one : 1≤v∞ (u k) := hi.trans lk
  have lt : v∞ (u k)<v∞ (a*u k) := by
    rw [map_mul]
    simpa using mul_lt_mul_of_pos_right large (lt_of_lt_of_le zero_lt_one one)
  have hm : v∞ (M.mulVec u k)≤v∞ (u k) := v∞.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul_right' (regular k j) _).trans (by simpa using top j (Finset.mem_univ _))
  exact (not_le_of_gt lt) ((response k) ▸ v∞.map_sub_le hm ((bounded k).trans one))

/-- A polynomial observer of a proper response, with constant row, vanishes
    identically. This supplies the annihilation test for a polynomial syzygy. -/
theorem zero_polynomial_response {M : Matrix J J F} {u b : J → F} {e : K} (he : e≠0)
    (regular : ∀ i j, v∞ (M i j)≤1) (bounded : ∀ i, v∞ (b i)≤1)
    (response : ∀ i, RatFunc.C e*RatFunc.X*u i=M.mulVec u i-b i)
    (row : J → K) (p : K[X]) (output : algebraMap K[X] F p=∑ i,RatFunc.C (row i)*u i) :
    p=0 := by
  have small := proper_response regular (large_parameter he) bounded response
  apply at_poly
  rw [output]
  apply v∞.map_sum_lt one_ne_zero
  intro j _
  rw [map_mul]
  exact ((mul_le_mul_right' (at_const (row j)) _).trans (one_mul _).le).trans_lt (small j)

/-- Any polynomial matrix entry bounded in degree by its common denominator
    is regular at infinity after division. -/
theorem regular_fraction {p s : K[X]} (ns : s≠0) (bound : p.natDegree≤s.natDegree) :
    v∞ (algebraMap K[X] F p / algebraMap K[X] F s)≤1 := by
  by_cases hp : p=0
  · rw [hp,map_zero,zero_div,map_zero];exact zero_le_one
  rw [map_div₀,div_le_iff₀,one_mul]
  · simp only [FunctionField.inftyValuation_apply,FunctionField.inftyValuation.polynomial _ hp,
      FunctionField.inftyValuation.polynomial _ ns,WithZero.coe_le_coe]
    change (p.natDegree : ℤ) ≤ (s.natDegree : ℤ)
    exact_mod_cast bound
  · rw [FunctionField.inftyValuation_apply,FunctionField.inftyValuation.polynomial _ ns];exact WithZero.zero_lt_coe _

#print axioms proper_response
#print axioms zero_polynomial_response
#print axioms regular_fraction
end
end WTensor.BinaryCover
