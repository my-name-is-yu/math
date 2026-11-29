import BinaryAssembly
import BinaryCyclicRank

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.StatementExamples
noncomputable section

open BinaryBlock

variable {K : Type*} [Field K]

/-- Divided-power entries: one at weight n, zero elsewhere. -/
def weightForm (K : Type*) [Field K] (n δ : ℕ) : BinaryForm K where
  d := 2*n+δ
  entry j := if j.val=n then 1 else 0

private theorem at_weight (n δ : ℕ) (p : K[X]) :
    (weightForm K n δ).moment p = p.coeff n := by
  let i : Fin (2*n+δ+1) := ⟨n,by omega⟩
  change (∑ j : Fin (2*n+δ+1), (if j.val=n then 1 else 0)*p.coeff j.val)=_
  have eq (j : Fin (2*n+δ+1)) : j.val=n ↔ j=i := by
    change j.val=i.val ↔ j=i
    exact Fin.val_inj
  simp only [eq, ite_mul, one_mul, zero_mul]
  simp [i]

/-- The cubic used in the general theorem agrees in every bit position with
    the target in the separate-mode rank theorems. -/
private theorem cubic_entries (m : ℕ) (p : ((_ : Fin m) × Fin 3) → Bool) :
    BinaryForm.product (fun _ : Fin m => weightForm K 1 1) p =
      powersW m (fun j => p ⟨j.1,j.2⟩) := by
  have localEntry (x y z : Bool) :
      (bitPower (K := K) x * bitPower y * bitPower z).coeff 1 = wEntry x y z := by
    cases x <;> cases y <;> cases z <;> simp [bitPower,wEntry,coeff_mul_X,coeff_one]
  unfold BinaryForm.product powersW
  apply Finset.prod_congr rfl
  intro i _
  rw [at_weight]
  change (∏ j : Fin 3, bitPower (K := K) (p ⟨i,j⟩)).coeff 1 = _
  rw [Fin.prod_univ_three]
  exact localEntry _ _ _

/-- The balanced quartic used below has unit entries exactly at Hamming weight two. -/
private theorem quartic_entries (p : Fin 4 → Bool) :
    (weightForm K 2 0).moment (∏ j,bitPower (p j)) =
      if bitWeight p=2 then 1 else 0 := by
  rw [at_weight]
  change (∏ j, if p j then (X : K[X]) else 1).coeff 2 = _
  rw [powers_of_bits,coeff_X_pow]
  simp [eq_comm]

private theorem has_entry (n δ : ℕ) : (weightForm K n δ).entry ≠ 0 := by
  intro h
  have z := congrFun h ⟨n,by change n<2*n+δ+1;omega⟩
  simp [weightForm] at z

/-- The chart gives a relation of degree n+1 and rules out every lower degree. -/
private theorem apolar_at_weight {n : ℕ} (hn : 0<n) (δ : ℕ) :
    (weightForm K n δ).apolarDegree = n+1 := by
  classical
  let F := weightForm K n δ
  let b := dickeBlock K n δ
  let C := dickeBlock_chart (K := K) hn δ
  apply le_antisymm
  · apply Nat.sInf_le (s := {k | F.relation k})
    refine ⟨C.g,C.monic.ne_zero,C.exactDegree.le,?_⟩
    intro Q h
    rw [at_weight]
    exact C.apolar Q (by simpa [BinaryBlock.degree,dickeBlock,F,weightForm] using h)
  · change n+1 ≤ F.apolarDegree
    by_contra! h
    obtain ⟨P,hP,dp,ann⟩ := F.smallest
    apply hP
    apply C.minimal P (by change P.natDegree≤n;omega)
    intro Q hQ
    change (P*Q).coeff n=0
    rw [← at_weight n δ]
    apply ann
    change Q.natDegree+n≤2*n+δ+0 at hQ
    change Q.natDegree+F.apolarDegree≤2*n+δ
    omega

private theorem reindexed {J L M : Type*} [Fintype J] [Fintype L] [CommMonoid M]
    (e : J ≃ L) (f : J → M) : (∏ j, f j) = ∏ k, f (e.symm k) :=
  Fintype.prod_equiv e _ _ fun j => by simp

/-- The Dicke block and the source form differ only in the indexing of their slots. -/
private theorem powers_match (n δ r : ℕ) :
    (weightForm K n δ).HasPowers r ↔
      HasBlockPowers (fun _ : Option Empty => dickeBlock K n δ) r := by
  classical
  let b := dickeBlock K n δ
  let e : b.Slot ≃ Fin (2*n+δ) :=
    Fintype.equivFinOfCardEq (by simp [Slot,b,dickeBlock];omega)
  constructor
  · rintro ⟨w,v,h⟩
    refine ⟨w,fun a _ => v a,fun p => ?_⟩
    let q : b.Slot → Bool := fun j => p ⟨none,j⟩
    have hp := h (fun j => q (e.symm j))
    rw [at_weight] at hp
    simp only [productTensor,Fintype.prod_option,Fintype.prod_empty,mul_one]
    change (∏ j, bitPower (q j)).coeff n = ∑ s, w s * ∏ j, v s (q j)
    rw [reindexed e (fun j => bitPower (K := K) (q j))]
    simp_rw [reindexed e (fun j => v _ (q j))]
    exact hp
  · rintro ⟨w,v,h⟩
    refine ⟨w,fun s => v s none,fun q => ?_⟩
    let p : ((i : Option Empty) × b.Slot) → Bool := fun j => q (e j.2)
    have hp := h p
    simp only [productTensor,Fintype.prod_option,Fintype.prod_empty,mul_one] at hp
    change (∏ j, bitPower (q (e j))).coeff n = ∑ s, w s * ∏ j, v s none (q (e j)) at hp
    rw [at_weight]
    rw [reindexed e (fun j => bitPower (K := K) (q (e j)))] at hp
    simp_rw [reindexed e (fun j => v _ none (q (e j))),Equiv.apply_symm_apply] at hp
    exact hp

/-- Use the previously proved single Dicke block case for the individual symmetric ranks. -/
private theorem symmetric_at_weight [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 0<n) (δ : ℕ) : (weightForm K n δ).symmetricRank=n+1+δ := by
  have eqsets : {r | (weightForm K n δ).HasPowers r} =
      {r | HasBlockPowers (fun _ : Option Empty => dickeBlock K n δ) r} :=
    Set.ext fun r => powers_match n δ r
  unfold BinaryForm.symmetricRank
  rw [eqsets]
  have rank := (repeated_dicke_rank (K := K) hn (fun _ : Option Empty => δ)).2.2
  simpa [blockPowerRank] using rank

private theorem constant_example [IsAlgClosed K] [CharZero K]
    (m : ℕ) [NeZero m] {n : ℕ} (hn : 0<n) (δ : ℕ) :
    let fs := fun _ : Fin m => weightForm K n δ
    let N := (n+1)^m + m * (δ * (n+1)^(m-1))
    ordinaryRank (BinaryForm.product fs)=N ∧ BinaryForm.productPowerRank fs=N := by
  classical
  have eq := (BinaryCover.binary_product_equality (fun _ : Fin m => weightForm K n δ)
    (fun _ => by change 0<2*n+δ;omega) (fun _ => has_entry n δ)).2
  have card (i : Fin m) : Fintype.card {j : Fin m // j≠i} = m-1 := by
    rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq,Fintype.card_fin]
  simpa [apolar_at_weight hn,symmetric_at_weight hn,card] using eq

/-- The general equality on the original cubic weight-one array. -/
theorem single_w [IsAlgClosed K] [CharZero K] :
    let fs := fun _ : Fin 1 => weightForm K 1 1
    ordinaryRank (BinaryForm.product fs)=3 ∧ BinaryForm.productPowerRank fs=3 :=
  constant_example 1 (by decide : 0<1) 1

/-- The general equality on two copies of the cubic in six separate modes. -/
theorem square_w [IsAlgClosed K] [CharZero K] :
    let fs := fun _ : Fin 2 => weightForm K 1 1
    ordinaryRank (BinaryForm.product fs)=8 ∧ BinaryForm.productPowerRank fs=8 :=
  constant_example 2 (by decide : 0<1) 1

/-- The general equality on the weight-two quartic. -/
theorem dicke_four_two [IsAlgClosed K] [CharZero K] :
    let fs := fun _ : Fin 1 => weightForm K 2 0
    ordinaryRank (BinaryForm.product fs)=3 ∧ BinaryForm.productPowerRank fs=3 :=
  constant_example 1 (by decide : 0<2) 0

#print axioms single_w
#print axioms square_w
#print axioms dicke_four_two

end
end WTensor.StatementExamples
