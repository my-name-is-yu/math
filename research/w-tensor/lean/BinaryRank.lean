import BinaryChart
import BinarySylvester

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor
noncomputable section

/-- In divided-power coordinates a binary symmetric tensor is specified by
    its d+1 entries, one for each Hamming weight. -/
structure BinaryForm (K : Type*) [Field K] where
  d : ℕ
  entry : Fin (d+1) → K

namespace BinaryForm
open BinaryBlock
variable {K : Type*} [Field K]

def moment (F : BinaryForm K) : K[X] →ₗ[K] K where
  toFun p := ∑ j, F.entry j * p.coeff j
  map_add' p q := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a p := by simp [Finset.mul_sum,mul_left_comm,smul_eq_mul]

@[simp] theorem moment_X (F : BinaryForm K) (j : Fin (F.d+1)) :
    F.moment (X^j.val) = F.entry j := by
  change (∑ i : Fin (F.d+1), F.entry i * (X^j.val : K[X]).coeff i) = _
  simp [coeff_X_pow,Fin.val_inj]

def product {I : Type*} [Fintype I] (F : I → BinaryForm K) :
    OrdinaryTensor K (fun _ : (i : I) × Fin (F i).d => Bool) :=
  fun p => ∏ i, (F i).moment (∏ j, bitPower (p ⟨i,j⟩))

/-- In a power decomposition every slot uses the same binary vector within a term. -/
def HasPowers (F : BinaryForm K) (r : ℕ) : Prop :=
  ∃ (w : Fin r → K) (v : Fin r → Bool → K),
    ∀ p : Fin F.d → Bool, F.moment (∏ j, bitPower (p j)) = ∑ s, w s * ∏ j, v s (p j)

/-- The projective point at infinity is allowed. Existence of a minimizing
    power decomposition is proved in symmetricRank_attained. -/
def symmetricRank (F : BinaryForm K) := sInf {r | F.HasPowers r}

def annihilates (F : BinaryForm K) (k : ℕ) (P : K[X]) : Prop :=
  ∀ Q : K[X], Q.natDegree+k ≤ F.d → F.moment (P*Q)=0

def relation (F : BinaryForm K) (k : ℕ) : Prop :=
  ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ k ∧ F.annihilates k P

def apolarDegree (F : BinaryForm K) := sInf {k | F.relation k}

theorem smallest (F : BinaryForm K) : F.relation F.apolarDegree :=
  Nat.sInf_mem (s := {k | F.relation k}) ⟨F.d+1,1,one_ne_zero,by simp,fun Q h => by omega⟩

theorem apolarDegree_pos (F : BinaryForm K) (hn : F.entry ≠ 0) : 0 < F.apolarDegree := by
  by_contra! h
  have zero : F.apolarDegree=0 := by omega
  obtain ⟨P,hP,dp,ann⟩ := zero ▸ F.smallest
  have pc := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
  have nz : P.coeff 0 ≠ 0 := by intro hz;rw [pc,hz,map_zero] at hP;exact hP rfl
  apply hn
  funext j
  have z := ann (X^j.val) (by simp;omega)
  rw [pc,← smul_eq_C_mul,map_smul,moment_X,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left nz

/-- The catalecticant with more columns than rows has a nonzero kernel. -/
theorem apolarDegree_le (F : BinaryForm K) (dpos : 0 < F.d) :
    F.apolarDegree ≤ F.d/2+1 := by
  classical
  let k := F.d/2+1
  have kd : k ≤ F.d := by dsimp [k]; omega
  let M : Matrix (Fin (F.d-k+1)) (Fin (k+1)) K :=
    fun j i => F.moment (X^i.val * X^j.val)
  have ni : ¬Function.Injective M.mulVecLin := by
    intro hi
    have z := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_fin] at z
    dsimp [k] at z
    omega
  have ex : ∃ v : Fin (k+1) → K, v ≠ 0 ∧ M.mulVec v = 0 := by
    by_contra! h
    apply ni
    apply (injective_iff_map_eq_zero M.mulVecLin).mpr
    intro v hv
    by_contra ne
    exact h v ne hv
  obtain ⟨v,vn,hv⟩ := ex
  have nz : coefficientsPoly v ≠ 0 := by
    intro he
    apply vn
    funext i
    simpa [coefficientsPoly_coeff] using congrArg (fun P : K[X] => P.coeff i) he
  apply Nat.sInf_le (s := {k | F.relation k})
  refine ⟨coefficientsPoly v,nz,coefficientsPoly_degree _,?_⟩
  intro Q hQ
  let b : BinaryBlock K := ⟨0,0,F.d,F.moment⟩
  have ann : b.Apolar k (coefficientsPoly v) := apolar_of_monomials _ _ _ fun j hj => by
    have hbd : j < F.d-k+1 := by simp [b,BinaryBlock.degree] at hj;omega
    rw [moment_sum]
    simpa [M,b,Matrix.mulVec,dotProduct,mul_comm] using congrFun hv ⟨j,hbd⟩
  exact ann Q (by simpa [b,BinaryBlock.degree,k] using hQ)

/-- Outputs of the chart choice. Powers are for the original form, and the
    slot count is its original degree. No conditions on the CP atoms enter. -/
structure Normal (F : BinaryForm K) where
  u : K
  b : BinaryBlock K
  degree_eq : b.degree = F.d
  moment_eq : b.value = F.moment.comp (back u F.d)
  c_eq : b.n+1 = F.apolarDegree
  chart : b.ApolarChart
  powers : F.HasPowers (b.n+1+b.hinges)

theorem powers_of_chart_nodes (F : BinaryForm K) (u : K) (b : BinaryBlock K)
    (hd : b.degree=F.d) (hm : b.value=F.moment.comp (back u F.d))
    {s : ℕ} (nodes : ∃ z w : Fin s → K, ∀ Q : K[X], Q.natDegree ≤ b.degree →
      b.value Q = ∑ i, w i * Q.eval (z i)) : F.HasPowers s := by
  obtain ⟨z,w,hw⟩ := nodes
  refine ⟨w,fun i y => (forward u 1 (bitPower y)).eval (z i),fun p => ?_⟩
  let P : K[X] := ∏ j, bitPower (p j)
  have dp : P.natDegree ≤ F.d := by simpa [P] using bits_degree (K := K) p
  have h := hw (forward u F.d P) (by rw [hd]; exact forward_bound dp)
  rw [hm,LinearMap.comp_apply,back_forward] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have e := forward_prod_bits (K := K) u p
  rw [Fintype.card_fin] at e
  rw [show P = ∏ j, bitPower (p j) from rfl,e,eval_prod]

/-- Find a monic chart and a symmetric-power budget for any nonzero binary
    form of positive degree over an algebraically closed field of characteristic zero. -/
theorem exists_normal_pure [IsAlgClosed K] [CharZero K] (F : BinaryForm K)
    (hd : 0 < F.d) (hn : F.entry ≠ 0) : ∃ N : F.Normal, N.b.hinges=0 ∨ N.b.passive=0 := by
  classical
  let n := F.apolarDegree-1
  have cn : n+1 = F.apolarDegree := by have := F.apolarDegree_pos hn; dsimp [n];omega
  have bound := F.apolarDegree_le hd
  have kd : F.apolarDegree ≤ F.d := by omega
  have nd : 2*n ≤ F.d := by omega
  obtain ⟨g,gn,dg,ag⟩ := F.smallest
  obtain ⟨u,hu⟩ : ∃ u : K, g.eval u ≠ 0 := by
    by_contra! h
    exact gn (Polynomial.funext (by simpa using h))
  let p := forward u F.apolarDegree g
  have dc : p.natDegree = F.apolarDegree := by
    apply le_antisymm (forward_bound dg)
    apply le_natDegree_of_ne_zero
    rwa [forward_top]
  have pn : p ≠ 0 := by
    intro h
    have eq := forward_top u F.apolarDegree g
    change p.coeff _ = _ at eq
    exact hu (by simpa [h] using eq.symm)
  let a := p.leadingCoeff⁻¹
  have an : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr pn)
  let G := C a*p
  have mon : G.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr pn))
  have dG : G.natDegree = n+1 := by simpa [G,natDegree_C_mul an,cn] using dc
  let gap := F.d-2*n
  let b : BinaryBlock K := ⟨n,if G.Separable then 0 else gap,if G.Separable then gap else 0,
    F.moment.comp (back u F.d)⟩
  have bd : b.degree = F.d := by
    by_cases sep : G.Separable <;> simp [b,BinaryBlock.degree,sep,gap] <;> omega
  have ann : b.Apolar (n+1) G := by
    intro Q hQ
    rw [bd,cn] at hQ
    have z := (apolar_change u F.d _ kd F.moment g dg).mp ag Q hQ
    change b.value ((C a*p)*Q)=0
    rw [mul_assoc,← smul_eq_C_mul,map_smul]
    change a • (F.moment.comp (back u F.d)) (p*Q) = 0
    rw [z,smul_zero]
  have minP (q : K[X]) (dq : q.natDegree ≤ n) (h : b.Apolar n q) : q=0 := by
    let Q := back u n q
    have dQ : Q.natDegree ≤ n := back_bound dq
    have aq : F.annihilates n Q := by
      apply (apolar_change u F.d n (by omega) _ Q dQ).mpr
      rw [forward_back]
      exact fun v hv => h v (by rwa [bd])
    by_contra ne
    have Qn : Q ≠ 0 := fun z => ne (by
      have eq := forward_back u n q
      change forward u n Q=q at eq
      simpa [z,forward] using eq.symm)
    have bad : F.apolarDegree ≤ n := Nat.sInf_le (show F.relation n from ⟨Q,Qn,dQ,aq⟩)
    omega
  have A : b.ApolarChart := ⟨G,mon,dG,ann,minP,fun hh => by
    apply double_dvd_of_not_separable
    intro hg
    simp [b,hg] at hh⟩
  refine ⟨⟨u,b,bd,rfl,cn,A,?_⟩,?_⟩
  rotate_left
  · by_cases sep : G.Separable <;> simp [b,sep]
  apply powers_of_chart_nodes F u b bd rfl
  by_cases sep : G.Separable
  · have h := nodes_of_separable_apolar b G mon sep (dG ▸ ann)
    rw [dG] at h
    have e : b.n+1+b.hinges=n+1 := by simp [b,sep]
    rw [e]
    exact h
  · have h := A.complementary_nodes
    have e : b.n+1+b.hinges+b.passive=b.n+1+b.hinges := by simp [b,sep]
    rwa [e] at h

theorem exists_normal [IsAlgClosed K] [CharZero K] (F : BinaryForm K)
    (hd : 0 < F.d) (hn : F.entry ≠ 0) : Nonempty F.Normal :=
  ⟨(F.exists_normal_pure hd hn).choose⟩

theorem symmetricRank_attained [IsAlgClosed K] [CharZero K] (F : BinaryForm K)
    (hd : 0 < F.d) (hn : F.entry ≠ 0) : F.HasPowers F.symmetricRank := by
  obtain ⟨N⟩ := F.exists_normal hd hn
  exact Nat.sInf_mem (s := {r | F.HasPowers r}) ⟨_,N.powers⟩

private theorem reindex_decomposition {I : Type*} [Fintype I] {J L : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, Fintype (L i)] (e : ∀ i, J i ≃ L i)
    (v : I → K[X] →ₗ[K] K) {r : ℕ}
    (h : HasOrdinaryDecomposition (Basis := fun _ : Sigma L => Bool)
      (fun p => ∏ i, v i (∏ j, bitPower (p ⟨i,j⟩))) r) :
    HasOrdinaryDecomposition (Basis := fun _ : Sigma J => Bool)
      (fun p => ∏ i, v i (∏ j, bitPower (p ⟨i,j⟩))) r := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun s j => f s ⟨j.1,e j.1 j.2⟩,fun p => ?_⟩
  let q : Sigma L → Bool := fun j => p ⟨j.1,(e j.1).symm j.2⟩
  have loc (i : I) : (∏ j : J i, bitPower (K := K) (p ⟨i,j⟩)) =
      ∏ k : L i, bitPower (q ⟨i,k⟩) :=
    Fintype.prod_equiv (e i) _ _ fun j => by change bitPower _ = bitPower (p ⟨i,(e i).symm ((e i) j)⟩); rw [Equiv.symm_apply_apply]
  simp_rw [loc]
  have eq := hf q
  change (∏ i, v i (∏ j, bitPower (q ⟨i,j⟩))) = _ at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.prod_sigma,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Fintype.prod_equiv (e i).symm
  intro j
  change f s ⟨i,j⟩ (q ⟨i,j⟩) = f s ⟨i,e i ((e i).symm j)⟩ (q ⟨i,j⟩)
  rw [Equiv.apply_symm_apply]

theorem normal_budget [IsAlgClosed K] [CharZero K]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (F : I → BinaryForm K)
    (degree_pos : ∀ i, 0 < (F i).d) (N : ∀ i, (F i).Normal) :
    (∏ i, ((N i).b.n+1)) + ∑ i, (N i).b.hinges *
      ∏ j : {j : I // j≠i}, ((N j).b.n+1) ≤ ordinaryRank (product F) := by
  classical
  let bs := fun i => (N i).b
  have cd (i : I) : Fintype.card ((bs i).Slot) = (F i).d := by
    rw [← (N i).degree_eq]
    simp [Slot,bs,BinaryBlock.degree]
    omega
  let e := fun i => Fintype.equivFinOfCardEq (cd i)
  let i0 : I := Classical.choice inferInstance
  letI : Nonempty ((i : I) × Fin (F i).d) := ⟨⟨i0,⟨0,degree_pos i0⟩⟩⟩
  apply (ordinaryRankAtLeast_iff _ _).mp
  intro r h
  have g := reindex_decomposition e (fun i => (F i).moment) h
  have cg := product_change (fun i => (F i).moment) (fun i => (N i).u) g
  have hbs : HasOrdinaryDecomposition (productTensor bs) r := by
    unfold productTensor coordinates
    change HasOrdinaryDecomposition (Basis := fun _ : (i : I) × (bs i).Slot => Bool)
      (fun p => ∏ i, (N i).b.value (∏ j, bitPower (p ⟨i,j⟩))) r
    simp_rw [(N _).moment_eq]
    simpa only [cd,LinearMap.comp_apply] using cg
  have lower := binary_product_budget bs (fun i => (N i).chart.rows) r hbs
  have cnt : (∏ i, ((bs i).n+1)) + ∑ i,
      (bs i).hinges * ∏ j : {j : I // j ≠ i}, ((bs j).n+1) ≤ r := by
    simpa [Hinge,Fintype.sum_sigma] using lower
  exact cnt

/-- Ordinary tensor rank of any finite nonempty product of nonzero binary forms
    of positive degrees, with a separate arbitrary binary vector in every slot.
    The bound uses the intrinsic apolar degrees and single-form symmetric ranks. -/
theorem ordinaryRank_product_ge [IsAlgClosed K] [CharZero K]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (F : I → BinaryForm K)
    (degree_pos : ∀ i, 0 < (F i).d) (nonzero : ∀ i, (F i).entry ≠ 0) :
    (∏ i, (F i).apolarDegree) + ∑ i,
      ((F i).symmetricRank - (F i).apolarDegree) *
        ∏ j : {j : I // j ≠ i}, (F j).apolarDegree ≤ ordinaryRank (product F) := by
  classical
  let N := fun i => Classical.choice ((F i).exists_normal (degree_pos i) (nonzero i))
  have cnt := normal_budget F degree_pos N
  let bs := fun i => (N i).b
  have eqc (i : I) : (bs i).n+1 = (F i).apolarDegree := (N i).c_eq
  change (∏ i, ((bs i).n+1)) + ∑ i, (bs i).hinges * ∏ j : {j : I // j ≠ i}, ((bs j).n+1) ≤ _ at cnt
  simp_rw [eqc] at cnt
  apply le_trans _ cnt
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_right
  have bnd : (F i).symmetricRank ≤ (N i).b.n+1+(N i).b.hinges := Nat.sInf_le ((N i).powers : (F i).HasPowers _)
  have cid := (N i).c_eq
  change (F i).symmetricRank-(F i).apolarDegree ≤ (N i).b.hinges
  omega

#print axioms symmetricRank_attained
#print axioms exists_normal
#print axioms ordinaryRank_product_ge

end BinaryForm
end
end WTensor
