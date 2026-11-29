import BinaryJetWeights

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryBlock
noncomputable section
variable {K : Type*} [Field K]

/-- From the original divided-power coefficients at weights 0 through n,
    H stores them in reverse order. All higher weights are zero. -/
def jetBlock (n δ : ℕ) (H : K[X]) : BinaryBlock K :=
  ⟨n,δ,0,(Polynomial.lcoeff K n).comp (LinearMap.mulRight K H)⟩

def jetBlock_chart [IsAlgClosed K] {n : ℕ} (hn : 0<n) (δ : ℕ) (H : K[X]) (h : H.eval 0 ≠ 0) :
    (jetBlock n δ H).ApolarChart where
  g := X^(n+1)
  monic := monic_X_pow _
  exactDegree := natDegree_X_pow _
  apolar := fun Q _ => by
    change (X^(n+1)*Q*H).coeff n=0
    simp [mul_assoc,coeff_X_pow_mul']
  minimal := by
    intro P hd ann
    have div : X^(n+1) ∣ P*H := X_pow_dvd_iff.mpr fun j hj => by
      have e := ann (X^(n-j)) (by simp [jetBlock,degree];omega)
      change (P*X^(n-j)*H).coeff n=0 at e
      rw [mul_right_comm] at e
      simpa [coeff_mul_X_pow', show n-(n-j)=j by omega] using e
    have cop : IsCoprime (X^(n+1) : K[X]) H := by
      apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
      intro x;by_cases z : x=0 <;> simp [z,h,pow_ne_zero]
    by_contra ne
    have le := natDegree_le_of_dvd (cop.dvd_of_dvd_mul_right div) ne
    rw [natDegree_X_pow] at le
    change P.natDegree≤n at hd
    omega
  repeated := by
    intro _
    exact ⟨0,X^(n-1),by simp [← pow_add,show 2+(n-1)=n+1 by omega]⟩

/-- Uniform equality for two arbitrary full jets of the same order.
    Both input coefficient lists may be identical. Each form has degree
    2n+dᵢ with dᵢ ≥ n and nonzero coefficient at weight n. -/
theorem jet_pair_rank [IsAlgClosed K] [CharZero K] (n d₁ d₂ : ℕ) (hn : 0<n)
    (dH : n≤d₁) (dJ : n≤d₂) (H J : K[X]) (hH : H.eval 0 ≠ 0) (hJ : J.eval 0 ≠ 0) :
    let bs := fun i : Bool => if i then jetBlock n d₂ J else jetBlock n d₁ H
    let N := (n+1)*(n+1+(d₁+d₂))
    HasBlockPowers bs N ∧ ordinaryRank (productTensor bs)=N ∧ blockPowerRank bs=N := by
  classical
  let bs (i : Bool) := if i then jetBlock n d₂ J else jetBlock n d₁ H
  let N := (n+1)*(n+1+(d₁+d₂))
  letI : Nonempty ((i : Bool) × (bs i).Slot) := ⟨⟨false,.inl (.inl ⟨0,hn⟩)⟩⟩
  obtain ⟨x,y,w,_,table⟩ := BinaryCover.jet_pair_weights n d₁ d₂ dH dJ H J hH hJ
  have upper : HasBlockPowers bs N := by
    refine ⟨w,fun s i bit => if bit then (if i then y s else x s) else 1,fun p => ?_⟩
    let j (i : Bool) := bitWeight (fun k : (bs i).Slot => p ⟨i,k⟩)
    have hj (i : Bool) : j i≤2*n+(if i then d₂ else d₁) := by
      apply (Finset.card_filter_le _ _).trans
      cases i <;> simp [bs,Slot,jetBlock] <;> omega
    have eq := table (j false) (j true) (hj false) (hj true)
    have bh (i : Bool) : ∏ k : (bs i).Slot, bitPower (K := K) (p ⟨i,k⟩) = X^(j i) :=
      powers_of_bits _ _
    simp only [productTensor,coordinates,bh,Fintype.prod_bool,powers_of_bits,Bool.false_eq_true,
      if_false,if_true]
    change (X^(j true)*J).coeff n * (X^(j false)*H).coeff n =
      ∑ s, w s * (y s^(j true) * x s^(j false))
    rw [mul_comm,eq]
    apply Finset.sum_congr rfl;intro s _;ring
  have charts (i : Bool) : (bs i).ApolarChart := by
    cases i
    · exact jetBlock_chart hn d₁ H hH
    · exact jetBlock_chart hn d₂ J hJ
  have lower := ordinaryRank_binary_product_chart bs charts
  have side (i : Bool) : (bs i).n+1=n+1 := by cases i <;> rfl
  have ccard (i : Bool) : Fintype.card {j : Bool // j ≠ i}=1 := by
    rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq,Fintype.card_bool]
  have bound : N≤ordinaryRank (productTensor bs) := by
    simp only [side,Finset.prod_const,Finset.card_univ,Fintype.card_bool,ccard,pow_one,Fintype.sum_bool] at lower
    change (n+1)^2 + (d₂*(n+1)+d₁*(n+1))≤_ at lower
    dsimp [N]
    convert lower using 1; ring
  exact ⟨upper,ranks_of_blockPowers bs upper bound⟩

#print axioms jet_pair_rank
end
end WTensor.BinaryBlock
