import BinaryCharacters

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryBlock
noncomputable section
variable {K : Type*} [Field K]

/-- One vector per block and per summand, with all slots of that block using
    the same vector. Weights are shared by all coordinates. -/
def HasBlockPowers {I : Type*} [Fintype I] (bs : I → BinaryBlock K) (r : ℕ) : Prop :=
  ∃ (w : Fin r → K) (v : Fin r → I → Bool → K), ∀ p,
    productTensor bs p = ∑ s, w s * ∏ i, ∏ j : (bs i).Slot, v s i (p ⟨i,j⟩)

def blockPowerRank {I : Type*} [Fintype I] (bs : I → BinaryBlock K) :=
  sInf {r | HasBlockPowers bs r}

theorem HasBlockPowers.ordinary {I : Type*} [Fintype I] (bs : I → BinaryBlock K)
    [Nonempty ((i : I) × (bs i).Slot)] {r : ℕ} (hr : HasBlockPowers bs r) :
    HasOrdinaryDecomposition (productTensor bs) r := by
  classical
  obtain ⟨w,v,h⟩ := hr
  let m : (i : I) × (bs i).Slot := Classical.choice inferInstance
  refine ⟨fun s i x => (if i=m then w s else 1) * v s i.1 x, fun p => ?_⟩
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (Finset.mem_univ m),Fintype.prod_sigma]

theorem ranks_of_blockPowers {I : Type*} [Fintype I] (bs : I → BinaryBlock K)
    [Nonempty ((i : I) × (bs i).Slot)] {N : ℕ} (upper : HasBlockPowers bs N)
    (bound : N ≤ ordinaryRank (productTensor bs)) :
    ordinaryRank (productTensor bs)=N ∧ blockPowerRank bs=N := by
  have exactRank := le_antisymm (Nat.sInf_le (s := {r | HasOrdinaryDecomposition (productTensor bs) r})
    (upper.ordinary bs)) bound
  have minimal := Nat.sInf_mem (s := {r | HasBlockPowers bs r}) ⟨N,upper⟩
  exact ⟨exactRank,le_antisymm (Nat.sInf_le (s := {r | HasBlockPowers bs r}) upper)
    (bound.trans (Nat.sInf_le (s := {r | HasOrdinaryDecomposition (productTensor bs) r})
      (HasBlockPowers.ordinary bs minimal)))⟩

/-- The original divided-power coefficient array of a Dicke block has one
    at weight n and zero at every other weight, in 2n+δ separate slots. -/
def dickeBlock (K : Type*) [Field K] (n δ : ℕ) : BinaryBlock K :=
  ⟨n,δ,0,Polynomial.lcoeff K n⟩

def dickeBlock_chart {n : ℕ} (hn : 0<n) (δ : ℕ) : (dickeBlock K n δ).ApolarChart where
  g := X^(n+1)
  monic := monic_X_pow _
  exactDegree := natDegree_X_pow _
  apolar := fun Q _ => by
    change ((X^(n+1))*Q).coeff n=0
    simp [coeff_X_pow_mul']
  minimal := by
    intro P hd ann
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases le : j ≤ n
    · have h := ann (X^(n-j)) (by simp [dickeBlock,degree];omega)
      change (P*X^(n-j)).coeff n=0 at h
      simpa [coeff_mul_X_pow', le, show n-(n-j)=j by omega] using h
    · exact coeff_eq_zero_of_natDegree_lt (show P.natDegree<j by change P.natDegree≤n at hd;omega)
  repeated := by
    intro _
    exact ⟨0,X^(n-1),by simp [← pow_add,show 2+(n-1)=n+1 by omega]⟩

def bitWeight {J : Type*} [Fintype J] (q : J → Bool) := (Finset.univ.filter fun j => q j).card

theorem powers_of_bits {J M : Type*} [Fintype J] [CommMonoid M] (q : J → Bool) (z : M) :
    (∏ j, if q j then z else 1) = z^bitWeight q := by
  classical
  rw [Finset.prod_ite]
  simp [bitWeight]

/-- Both ranks are attained by the same N ordered points. The kernel checks
    the lower certificate against the original coefficient arrays. -/
theorem repeated_dicke_rank [IsAlgClosed K] [CharZero K] {I : Type*} [Fintype I]
    {n : ℕ} (hn : 0<n) (δ : Option I → ℕ) :
    let bs := fun i => dickeBlock K n (δ i)
    let N := (n+1+∑ i, δ i)*(n+1)^Fintype.card I
    HasBlockPowers bs N ∧ ordinaryRank (productTensor bs) = N ∧ blockPowerRank bs = N := by
  classical
  let bs := fun i => dickeBlock K n (δ i)
  let N := (n+1+∑ i, δ i)*(n+1)^Fintype.card I
  letI : Nonempty ((i : Option I) × (bs i).Slot) := ⟨⟨none,.inl (.inl ⟨0,hn⟩)⟩⟩
  obtain ⟨pts,w,_,table⟩ := BinaryCover.repeated_monomial_weights (K := K) (Nat.succ_pos n) δ
  have upper : HasBlockPowers bs N := by
    refine ⟨w,fun s i bit => if bit then pts s i else 1,fun p => ?_⟩
    let j (i : Option I) := bitWeight (fun k : (bs i).Slot => p ⟨i,k⟩)
    have hj (i : Option I) : j i ≤ 2*((n+1)-1)+δ i := by
      have h := Finset.card_filter_le Finset.univ (fun k : (bs i).Slot => p ⟨i,k⟩ = true)
      apply h.trans
      simp [Slot,bs,dickeBlock];omega
    have left (i : Option I) : (bs i).coordinates (fun k => p ⟨i,k⟩) = if j i=n then 1 else 0 := by
      change (∏ k, if p ⟨i,k⟩ then (X : K[X]) else 1).coeff n = _
      rw [powers_of_bits,coeff_X_pow]
      simp only [j,eq_comm]
    have eq := table j hj
    simp only [Nat.succ_sub_one] at eq
    simp only [productTensor,left,powers_of_bits]
    change (∏ i, if j i=n then (1:K) else 0) = ∑ s, w s * ∏ i, pts s i ^ j i
    rw [eq]
    by_cases h : ∀ i, j i=n
    · simp [h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have lower := ordinaryRank_binary_product_chart bs (fun i => dickeBlock_chart hn (δ i))
  have card (i : Option I) : Fintype.card {j : Option I // j ≠ i} = Fintype.card I := by
    rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq,Fintype.card_option]
    omega
  have bound : N ≤ ordinaryRank (productTensor bs) := by
    simp only [bs,dickeBlock,Finset.prod_const,Finset.card_univ,Fintype.card_option,card] at lower
    change (n+1+∑ i,δ i)*(n+1)^Fintype.card I ≤ _
    rwa [add_mul,Finset.sum_mul,← pow_succ']
  exact ⟨upper,ranks_of_blockPowers bs upper bound⟩

#print axioms repeated_dicke_rank
end
end WTensor.BinaryBlock
