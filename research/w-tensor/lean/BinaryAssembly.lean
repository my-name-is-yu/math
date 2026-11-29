import BinaryDegree
import BinaryCyclicRank
open scoped BigOperators Polynomial TensorProduct
open Polynomial
universe u
namespace WTensor
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]
namespace BinaryForm
open BinaryBlock

/-- Each summand uses one binary vector per form, repeated over its original
    slots. We retain its scalar weight separately. -/
def HasProductPowers {I : Type*} [Fintype I] (fs : I → BinaryForm K) (r : ℕ) : Prop :=
  ∃ (w : Fin r → K) (v : Fin r → I → Bool → K), ∀ p : (i : I) → Fin (fs i).d → Bool,
    ∏ i,(fs i).moment (∏ j,bitPower (p i j))=∑ a,w a*∏ i,∏ j,v a i (p i j)

def productPowerRank {I : Type*} [Fintype I] (fs : I → BinaryForm K) :=
  sInf {r | HasProductPowers fs r}

theorem HasProductPowers.ordinary {I : Type*} [Fintype I] (fs : I → BinaryForm K)
    [Nonempty ((i : I) × Fin (fs i).d)] {r : ℕ} (h : HasProductPowers fs r) :
    HasOrdinaryDecomposition (product fs) r := by
  classical
  obtain ⟨w,v,hw⟩ := h
  let m : (i : I) × Fin (fs i).d := Classical.choice inferInstance
  refine ⟨fun s i x => (if i=m then w s else 1)*v s i.1 x,fun p => ?_⟩
  rw [product,hw (fun i j => p ⟨i,j⟩)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (Finset.mem_univ m),Fintype.prod_sigma]

/-- The Gram bound for a single normal chart decides which factors require
    the entire degree gap. A factor with no excess has a minimum power sum. -/
theorem gap_alternative [IsAlgClosed K] [CharZero K] (f : BinaryForm K)
    (hd : 0<f.d) (hn : f.entry≠0) :
    f.symmetricRank=f.apolarDegree ∨
    f.d-2*(f.apolarDegree-1)=f.symmetricRank-f.apolarDegree := by
  classical
  obtain ⟨N,pure⟩ := f.exists_normal_pure hd hn
  let fs := fun _ : Unit => f
  have h := f.symmetricRank_attained hd hn
  have upper : HasProductPowers fs f.symmetricRank := by
    obtain ⟨w,v,hw⟩ := h
    exact ⟨w,fun a _ => v a,fun p => by simpa [fs] using hw (p ())⟩
  letI : Nonempty ((i : Unit) × Fin (fs i).d) := ⟨⟨(),⟨0,hd⟩⟩⟩
  have lower := normal_budget fs (fun _ => hd) (fun _ => N)
  have le := lower.trans (Nat.sInf_le (s := {r | HasOrdinaryDecomposition (product fs) r}) (upper.ordinary fs))
  have emptyprod (i : Unit) : (∏ _j : {j : Unit // j≠i},(N.b.n+1))=1 := by
    letI : IsEmpty {j : Unit // j≠i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
    exact Fintype.prod_empty _
  have one : N.b.n+1+N.b.hinges≤f.symmetricRank := by simpa [emptyprod] using le
  have two : f.symmetricRank≤N.b.n+1+N.b.hinges := Nat.sInf_le (s := {r | f.HasPowers r}) N.powers
  have dc := N.degree_eq
  change 2*N.b.n+N.b.hinges+N.b.passive=f.d at dc
  have cc := N.c_eq
  rcases pure with hh | pp
  · left;omega
  · right;omega

end BinaryForm
namespace BinaryCover

private theorem enum_source {I : Type*} [Fintype I] (a : I → SourceBlock K) :
    ∃ (s : List (SourceBlock K)) (e : I ≃ Fin s.length), ∀ i,s.get (e i)=a i := by
  let v := Fintype.equivFin I
  let s := List.ofFn (fun i => a (v.symm i))
  let e : I ≃ Fin s.length := v.trans (finCongr (by simp [s]))
  refine ⟨s,e,fun i => ?_⟩
  simp [s,List.get_ofFn,e]

def boxSize {I : Type*} [Fintype I] (c gap : I → ℕ) : ℕ :=
  (∏ i,c i) + ∑ i,gap i * ((∏ j,c j)/c i)

private theorem enum_size {I : Type*} [Fintype I] (a : I → SourceBlock K)
    (s : List (SourceBlock K)) (e : I ≃ Fin s.length) (eq : ∀ i,s.get (e i)=a i) :
    cutSize (s.map (fun f => f.model.block))=boxSize (fun i => (a i).model.block.n+1)
      (fun i => (a i).model.block.δ) := by
  classical
  have prod (fn : SourceBlock K → ℕ) : (s.map fn).prod=∏ i,fn (a i) := by
    rw [← Fin.prod_univ_fun_getElem]
    exact (Fintype.prod_equiv e _ _ (fun i => congrArg fn (eq i).symm)).symm
  have sum (fn : SourceBlock K → ℕ) : (s.map fn).sum=∑ i,fn (a i) := by
    rw [← Fin.sum_univ_fun_getElem]
    exact (Fintype.sum_equiv e _ _ (fun i => congrArg fn (eq i).symm)).symm
  simp only [cutSize,dimension,List.map_map,Function.comp_def,boxSize]
  rw [prod,sum]
  rfl

private theorem bounded_polynomial (P : K[X]) {d : ℕ} (h : P.natDegree≤d) :
    P=∑ k : Fin (d+1),P.coeff k • (X^k.val : K[X]) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j • (X^j : K[X]))]
  simpa only [smul_eq_C_mul,C_mul_X_pow_eq_monomial] using P.as_sum_range' (d+1) (by omega)

/-- Multilinearity extends a common monomial quadrature to all tests of
    bounded degree. Each finite sum uses the same weights. -/
theorem polynomial_box_rule {I S : Type*} [Fintype I] [Fintype S]
    (d : I → ℕ) (m : I → K[X] →ₗ[K] K) (z : S → I → K) (w : S → K)
    (rule : ∀ k : I → ℕ,(∀ i,k i≤d i) →
      ∏ i,m i (X^k i)=∑ a,w a*∏ i,z a i^k i)
    (P : I → K[X]) (range : ∀ i,(P i).natDegree≤d i) :
    ∏ i,m i (P i)=∑ a,w a*∏ i,(P i).eval (z a i) := by
  classical
  let J := (i : I) → Fin (d i+1)
  have localM i : m i (P i)=∑ k : Fin (d i+1),(P i).coeff k*m i (X^k.val) := by
    conv_lhs => rw [bounded_polynomial (P i) (range i),map_sum]
    simp only [map_smul,smul_eq_mul]
  have localE a i : (P i).eval (z a i)=∑ k : Fin (d i+1),(P i).coeff k*(z a i)^k.val := by
    conv_lhs => rw [bounded_polynomial (P i) (range i)]
    simp [smul_eq_C_mul,eval_finset_sum]
  simp_rw [localM,localE,Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]
  have part (k : J) := rule (fun i => (k i).val) (fun i => Nat.le_of_lt_succ (k i).isLt)
  simp_rw [part,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  ring


/-- Every input list gives a power decomposition in its original binary slots.
    The count here includes all degree gaps; the sharp statement below treats
    the factors attaining their apolar degree by direct power sums. -/
theorem source_product_powers [IsAlgClosed K] [CharZero K] {I : Type*} [Fintype I]
    (fs : I → BinaryForm K) (hd : ∀ i,0<(fs i).d) (hn : ∀ i,(fs i).entry≠0) :
    BinaryForm.HasProductPowers fs (boxSize (fun i => (fs i).apolarDegree)
      (fun i => (fs i).d-2*((fs i).apolarDegree-1))) := by
  classical
  let model := fun i => Classical.choice (input_pencil (fs i) (hd i) (hn i))
  let a (i : I) : SourceBlock K := ⟨fs i,model i⟩
  obtain ⟨s,e,eq⟩ := enum_source a
  have cnt := enum_size a s e eq
  have gap (i : I) : (a i).model.block.δ=(fs i).d-2*((fs i).apolarDegree-1) := by
    have h := (model i).count
    have d := (model i).degree
    change (model i).block.δ=_
    omega
  simp_rw [gap,show ∀ i,(a i).model.block.n+1=(fs i).apolarDegree from fun i => (model i).count] at cnt
  have nodes := source_affine_nodes s
  dsimp only at nodes
  rw [cnt] at nodes
  obtain ⟨w,z,hw⟩ := nodes
  let Z := fun j i => z j (e i)
  have moments (k : I → ℕ) (lim : ∀ i,k i≤(fs i).d) :
      (∏ i,(model i).moment (X^k i))=∑ j,w j*∏ i,Z j i^k i := by
    let K' := fun b => k (e.symm b)
    have bound (b) : K' b≤(s.get b).form.d := by
      obtain ⟨i,rfl⟩ := e.surjective b
      rw [eq];simpa only [K',Equiv.symm_apply_apply] using lim i
    have first : (∏ i,(model i).moment (X^k i))=∏ b,(s.get b).model.moment (X^K' b) := by
      apply Fintype.prod_equiv e
      intro i
      rw [eq];simp only [K',Equiv.symm_apply_apply];rfl
    rw [first,hw K' bound]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (Fintype.prod_equiv e _ _ (fun i => by simp [K',Z])).symm
  let v := fun j i b => (BinaryBlock.forward (model i).normal.u 1 (BinaryBlock.bitPower b)).eval
    (Z j i+(model i).translate)
  refine ⟨w,v,fun p => ?_⟩
  let P i := ∏ j,BinaryBlock.bitPower (K := K) (p i j)
  let Q i := (BinaryBlock.forward (model i).normal.u (fs i).d (P i)).comp (X+C (model i).translate)
  have deg (i) : (Q i).natDegree≤(fs i).d := by
    have dP : (P i).natDegree≤(fs i).d := by simpa [P] using BinaryBlock.bits_degree (K := K) (p i)
    simpa [Q,natDegree_comp] using BinaryBlock.forward_bound (u := (model i).normal.u) dP
  have recover (i) : (fs i).moment (P i)=(model i).moment (Q i) :=
    ((model i).original_test (P i)).symm
  change (∏ i,(fs i).moment (P i))=_
  simp_rw [recover]
  rw [polynomial_box_rule _ _ _ _ moments Q deg]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have forward := BinaryBlock.forward_prod_bits (K := K) (model i).normal.u (p i)
  rw [Fintype.card_fin] at forward
  simp [Q,P,eval_comp,forward,eval_prod,v]


private theorem add_power_factors {I : Type*} [Fintype I] (fs : I → BinaryForm K)
    (active : I → Prop) [DecidablePred active] (c : I → ℕ) (r : ℕ)
    (hard : BinaryForm.HasProductPowers (fun i : {j // active j} => fs i) r)
    (easy : ∀ i : {j // ¬active j},(fs i).HasPowers (c i)) :
    BinaryForm.HasProductPowers fs (r*∏ i : {j // ¬active j},c i) := by
  classical
  let A := {i // active i}
  let B := {i // ¬active i}
  let J := (i : B) → Fin (c i)
  let E := Fin r × J
  obtain ⟨w,z,hw⟩ := hard
  choose a v ha using easy
  let weight (x : E) := w x.1*∏ i,a i (x.2 i)
  let vec (x : E) (i : I) := if h : active i then z x.1 ⟨i,h⟩ else v ⟨i,h⟩ (x.2 ⟨i,h⟩)
  have card : Fintype.card E=r*∏ i : B,c i := by simp [E,J,Fintype.card_pi]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun s => weight (e.symm s),fun s => vec (e.symm s),fun p => ?_⟩
  have split (fn : I → K) : (∏ i,fn i)=(∏ i : A, fn i)*(∏ i : B,fn i) :=
    (Fintype.prod_subtype_mul_prod_subtype active fn).symm
  rw [← Fintype.sum_equiv e (fun x => weight x*∏ i,∏ j,vec x i (p i j)) _ (by simp)]
  rw [split (fun i => (fs i).moment _),hw (fun i j => p i j)]
  have easyprod : (∏ i : B,(fs i).moment (∏ j,BinaryBlock.bitPower (p i j)))=
      ∑ k : J, ∏ i,a i (k i)*∏ j,v i (k i) (p i j) := by
    simp_rw [fun i : B => ha i (p i)]
    exact Fintype.prod_sum _
  rw [easyprod,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [split (fun i => ∏ j,vec (s,k) i (p i j)),Finset.prod_mul_distrib]
  have left (i : A) : vec (s,k) i=z s i := dif_pos i.property
  have right (i : B) : vec (s,k) i=v i (k i) := dif_neg i.property
  simp_rw [left,right]
  dsimp only [weight]
  ring

private theorem split_count {I : Type*} [Fintype I] (c t : I → ℕ) (pc : ∀ i,0<c i)
    (active : I → Prop) [DecidablePred active] (zero : ∀ i,¬active i → t i=0) :
    boxSize (fun i : {i // active i} => c i) (fun i => t i) *
      (∏ i : {i // ¬active i},c i) = boxSize c t := by
  classical
  let A := {i // active i}
  let B := {i // ¬active i}
  let C := ∏ i : A,c i
  let E := ∏ i : B,c i
  have split : (∏ i,c i)=C*E := (Fintype.prod_subtype_mul_prod_subtype active c).symm
  unfold boxSize
  change (C+∑ i : A,t i*(C/c i))*E=(∏ i,c i)+∑ i,t i*((∏ j,c j)/c i)
  rw [split,add_mul,Finset.sum_mul]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype active (fun i => t i*(C*E/c i))]
  have zeros : (∑ i : B,t i*(C*E/c i))=0 := Finset.sum_eq_zero fun i _ => by rw [zero _ i.property,zero_mul]
  rw [zeros,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have fact : C=c i*∏ j : {j : A // j≠i},c j.val := Fintype.prod_eq_mul_prod_subtype_ne _ i
  rw [fact,Nat.mul_div_cancel_left _ (pc _),mul_assoc (c i),Nat.mul_div_cancel_left _ (pc _),mul_assoc]

/-- Both notions of rank for a product of arbitrary nonzero binary forms,
    starting with the original entries in every slot. -/
theorem binary_product_equality [IsAlgClosed K] [CharZero K] {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (fs : I → BinaryForm K)
    (hd : ∀ i,0<(fs i).d) (hn : ∀ i,(fs i).entry≠0) :
    let c := fun i => (fs i).apolarDegree
    let r := fun i => (fs i).symmetricRank
    let N := (∏ i,c i)+∑ i,(r i-c i)*∏ j : {j : I // j≠i},c j
    BinaryForm.HasProductPowers fs N ∧ ordinaryRank (BinaryForm.product fs)=N ∧
      BinaryForm.productPowerRank fs=N := by
  classical
  let c := fun i => (fs i).apolarDegree
  let r := fun i => (fs i).symmetricRank
  let t := fun i => r i-c i
  let active := fun i => r i≠c i
  let A := {i // active i}
  let B := {i // ¬active i}
  let N := (∏ i,c i)+∑ i,t i*∏ j : {j : I // j≠i},c j
  have pc (i) : 0<c i := (fs i).apolarDegree_pos (hn i)
  have gaps (i : A) : (fs i).d-2*(c i-1)=t i :=
    ((fs i).gap_alternative (hd i) (hn i)).resolve_left i.property
  have easy (i : B) : (fs i).HasPowers (c i) := by
    have same : r i=c i := not_ne_iff.mp i.property
    rw [← same];exact (fs i).symmetricRank_attained (hd i) (hn i)
  have hard := source_product_powers (fun i : A => fs i) (fun i => hd i) (fun i => hn i)
  change BinaryForm.HasProductPowers (fun i : A => fs i) (boxSize (fun i : A => c i) (fun i => (fs i).d-2*(c i-1))) at hard
  simp_rw [gaps] at hard
  have upper := add_power_factors fs active c _ hard easy
  have cnt := split_count c t pc active (fun i h => Nat.sub_eq_zero_of_le (not_ne_iff.mp h).le)
  rw [cnt] at upper
  have total : boxSize c t=N := by
    unfold boxSize N
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.prod_eq_mul_prod_subtype_ne c i,Nat.mul_div_cancel_left _ (pc _)]
  rw [total] at upper
  let i := Classical.choice (inferInstance : Nonempty I)
  letI : Nonempty ((i : I) × Fin (fs i).d) := ⟨⟨i,⟨0,hd i⟩⟩⟩
  have low : N≤ordinaryRank (BinaryForm.product fs) := BinaryForm.ordinaryRank_product_ge fs hd hn
  have ordinary : ordinaryRank (BinaryForm.product fs)=N :=
    le_antisymm (Nat.sInf_le (s := {k | HasOrdinaryDecomposition (BinaryForm.product fs) k}) (upper.ordinary fs)) low
  have best := Nat.sInf_mem (s := {k | BinaryForm.HasProductPowers fs k}) ⟨N,upper⟩
  exact ⟨upper,ordinary,le_antisymm (Nat.sInf_le upper) (low.trans
    (Nat.sInf_le (s := {k | HasOrdinaryDecomposition (BinaryForm.product fs) k}) (best.ordinary fs)))⟩

#print axioms BinaryForm.gap_alternative
#print axioms polynomial_box_rule
#print axioms source_product_powers
#print axioms binary_product_equality

end BinaryCover
end
end WTensor
