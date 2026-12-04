import Mathlib

namespace PointExtraction
open Matrix Finset

/-- Extract the squarefree coefficient using any one-coordinate weights of mean zero. -/
theorem extract {R T : Type*} [CommRing R] [Fintype T] {n : ℕ}
    (w v : T → R) (hz : ∑ z,w z=0) (A : Matrix (Fin n) (Fin n) R) :
    (∑ x : Fin n → T, (∏ i,w (x i))*∏ i,(A *ᵥ (fun k => v (x k))) i) =
      (∑ z,w z*v z)^n*A.permanent := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  let term (f : Fin n → Fin n) := ∏ i,A i (f i)
  have moment (f : Fin n → Fin n) :
      (∑ x : Fin n → T,(∏ i,w (x i))*∏ i,v (x (f i))) =
      if Function.Bijective f then (∑ z,w z*v z)^n else 0 := by
    split_ifs with hf
    · let e := Equiv.ofBijective f hf
      have perm (x : Fin n → T) : (∏ i,v (x (f i))) = ∏ i,v (x i) :=
        e.prod_comp (fun i => v (x i))
      simp_rw [perm,←prod_mul_distrib]
      rw [←Fintype.prod_sum (fun (_ : Fin n) z => w z*v z)]
      simp
    · have ns : ¬Function.Surjective f := fun hs => hf ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
      unfold Function.Surjective at ns
      push Not at ns
      obtain ⟨j,hj⟩ := ns
      let d (k : Fin n) := (univ.filter fun i => f i=k).card
      have fibers (x : Fin n → T) : (∏ i,v (x (f i)))=∏ k,v (x k)^d k := by
        simpa [d] using (prod_fiberwise' univ f (fun k => v (x k))).symm
      simp_rw [fibers,←prod_mul_distrib]
      rw [←Fintype.prod_sum (fun (i : Fin n) z => w z*v z^d i)]
      apply prod_eq_zero (mem_univ j)
      simpa [d,hj] using hz
  have ev (f : Fin n → Fin n) : (∑ x : Fin n → T,
      (∏ i,w (x i))*∏ i,A i (f i)*v (x (f i))) =
      (if Function.Bijective f then (∑ z,w z*v z)^n else 0)*term f := by
    rw [←moment,Finset.sum_mul]
    apply sum_congr rfl; intro x _
    rw [prod_mul_distrib]; unfold term; ring
  simp_rw [ev]
  rw [←Matrix.permanent_transpose A,Matrix.permanent,Finset.mul_sum]
  let e : Equiv.Perm (Fin n) ≃ {f : Fin n → Fin n // Function.Bijective f} :=
    ⟨fun σ => ⟨σ,σ.bijective⟩,fun f => Equiv.ofBijective f.val f.property,
      by intro σ; ext; rfl,by intro f; rfl⟩
  simp only [ite_mul,zero_mul,←Finset.sum_filter]
  rw [←Finset.sum_attach]
  apply Fintype.sum_equiv _ _ _ _
  · exact (Equiv.subtypeEquivRight (fun f => by simp)).trans e.symm
  · intro i; rfl

theorem prime_permanent (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    A.permanent=(-1)^n * ∑ x : Fin n → ZMod p, ∏ i, (x i)^(p-2)*(A *ᵥ x) i := by
  have hp := (Fact.out : p.Prime).two_le
  have hz : (∑ z : ZMod p,z^(p-2))=0 :=
    FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have one (z : ZMod p) : z^(p-2)*z=if z=0 then 0 else 1 := by
    by_cases h : z=0
    · simp [h]
    · rw [if_neg h,←pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one h]
  have hm : (∑ z : ZMod p,z^(p-2)*z)= -1 := by
    simp_rw [one]
    have add (z : ZMod p) : (if z=0 then 0 else 1 : ZMod p)=1-(if z=0 then 1 else 0) := by
      split_ifs <;> simp
    simp_rw [add]; simp [sum_sub_distrib,ZMod.card]
  have e := extract (fun z : ZMod p => z^(p-2)) id hz A
  simp only [id_eq,hm] at e
  simp_rw [prod_mul_distrib]
  rw [e,←mul_assoc,←mul_pow]; simp

def sgn (b : Bool) : ℤ := if b then -1 else 1
theorem glynn_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (∑ x : Fin n → Bool,(∏ i,sgn (x i))*∏ i,(A *ᵥ (fun i => sgn (x i))) i)=
      2^n*A.permanent := by
  have eq := extract sgn sgn (by decide) A
  simpa only [show (∑ z,sgn z*sgn z)=2 by decide] using eq

#print axioms extract
#print axioms prime_permanent
#print axioms glynn_int
end PointExtraction
