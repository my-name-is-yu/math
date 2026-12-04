import Core.CumulantPins
import Core.RectangleIdentities
import Mathlib.LinearAlgebra.Matrix.Rank
namespace IndependentLayers
open Finset Matrix Equiv
variable {N : ℕ} {R : Type*} [CommRing R]
abbrev Sq (N : ℕ) (R : Type*) := Matrix (Fin N) (Fin N) R
noncomputable abbrev D (A : Sq N R) (q : R) := Cumulant.D q (fun i j => decide (i < j)) A
noncomputable def shifted (A : Sq N R) : Polynomial R :=
  D (A.map Polynomial.C) (Polynomial.X + Polynomial.C (-1))
noncomputable def signedLayer (A : Sq N R) (t : ℕ) : R :=
  ∑ σ : Perm (Fin N), ((σ.sign : ℤ) : R) * ((MarkedSign.invs σ).card.choose t : R) * CumulantPins.term A σ

theorem taylor (A : Sq N R) (t : ℕ) :
    (shifted A).coeff t = (-1:R)^t * signedLayer A t := by
  classical
  simp only [shifted, D, Cumulant.D, Polynomial.finsetSum_coeff, Cumulant.invs_fin,
    Matrix.map_apply, ← map_prod, Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow,
    signedLayer, mul_sum, MarkedSign.sign_eq, Int.cast_pow, Int.cast_neg, Int.cast_one,
    CumulantPins.term]
  apply sum_congr rfl
  intro σ _
  generalize (MarkedSign.invs σ).card = s
  by_cases h : t ≤ s
  · have he : (-1:R)^t * (-1)^s = (-1)^(s-t) := by
      calc (-1:R)^t * (-1)^s = (-1:R)^((s-t)+2*t) := by rw [← pow_add]; congr 1; omega
           _ = _ := by simp [pow_add,pow_mul]
    rw [← he]; ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem at_neg_one (A : Sq N R) : D A (-1) = A.det := Cumulant.D_neg_one A
theorem at_one (A : Sq N R) : D A 1 = A.permanent := by
  rw [← Matrix.permanent_transpose]
  simp [D,Cumulant.D,Matrix.permanent]

theorem as_marked (A : Sq N R) (t : ℕ) :
    signedLayer A t = MarkedSign.layer univ MarkedSign.invs (CumulantPins.term A) t := by
  classical
  unfold signedLayer MarkedSign.layer MarkedSign.pin
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  rw [← sum_filter]
  have eq : (univ.filter (fun F : Finset (MarkedSign.edges N) => F.card = t)).filter
      (fun F => F ⊆ MarkedSign.invs σ) = (MarkedSign.invs σ).powersetCard t := by
    ext; simp [mem_powersetCard,and_comm]
  rw [eq,sum_const,card_powersetCard,nsmul_eq_mul,MarkedSign.sign_eq]
  push_cast; ring

theorem permanent_expansion (A : Sq N R) :
    A.permanent = ∑ t ∈ range (N*N+1), (-2:R)^t * signedLayer A t := by
  simp only [as_marked]
  simpa [MarkedSign.edges,← at_one,D,Cumulant.D,CumulantPins.term] using
    MarkedSign.grouped univ MarkedSign.invs (CumulantPins.term A)

theorem layer_zero_of_lt (A : Sq N R) {t : ℕ} (h : N*N < t) : signedLayer A t = 0 := by
  apply sum_eq_zero; intro σ _
  have hh := (MarkedSign.invs σ).card_le_univ
  simp [MarkedSign.edges] at hh
  simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hh h)]

theorem permanent_truncated (A : Sq N R) (K : ℕ) (h : (2:R)^K=0) :
    A.permanent = ∑ t ∈ range K, (-2:R)^t * signedLayer A t := by
  rw [permanent_expansion]
  apply sum_congr_of_eq_on_inter <;> intro t ht hn
  · have hk : K ≤ t := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
    rw [← Nat.sub_add_cancel hk, pow_add]
    have hz : (-2:R)^K=0 := by rw [neg_pow,h,mul_zero]
    rw [hz,mul_zero,zero_mul]
  · rw [layer_zero_of_lt A (by simp only [mem_range,not_lt] at hn; omega),mul_zero]
  · rfl

end IndependentLayers
