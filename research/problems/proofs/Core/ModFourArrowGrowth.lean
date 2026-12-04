import Core.ModFourOrbitGrowth

namespace ModFourGrowth
open Matrix Equiv Finset
noncomputable section
variable {R : Type*} [CommRing R]

private def duplicate {ι : Type*} (i : ι) : Option ι → ι := fun o => o.getD i

/-- The two copies occupy the first two slots; the rest are in the order of succAbove. -/
private def slots {n : ℕ} (i : Fin (n+1)) : (Fin 2 ⊕ Fin n) ≃ Option (Fin (n+1)) := by
  let f : Fin 2 ⊕ Fin n → Option (Fin (n+1)) :=
    Sum.elim (fun a => if a=0 then none else some i) (fun a => some (i.succAbove a))
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => fin_cases a <;> fin_cases b <;> simp_all [f]
      | inr b => fin_cases a <;> simp_all [f,Fin.ne_succAbove]
    | inr a =>
      cases b with
      | inl b => fin_cases b <;> simp_all [f,Fin.succAbove_ne]
      | inr b => simpa [f] using h
  · rintro (_|x)
    · exact ⟨Sum.inl 0,by simp [f]⟩
    · by_cases h : x=i
      · exact ⟨Sum.inl 1,by simp [f,h]⟩
      · obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq h
        exact ⟨Sum.inr a,by simp [f,ha]⟩

private theorem per_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ R) (p q : ι ≃ κ) : (A.submatrix p q).permanent=A.permanent := by
  let e : Perm ι ≃ Perm κ :=
    { toFun := fun σ => (q.symm.trans σ).trans p
      invFun := fun τ => (q.trans τ).trans p.symm
      left_inv := by intro σ; ext; simp
      right_inv := by intro τ; ext; simp }
  unfold Matrix.permanent
  apply Fintype.sum_equiv e
  intro σ
  apply Fintype.prod_equiv q; intro j; simp [e]

theorem duplicated_minor {n : ℕ} (four : (4:R)=0) (T : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i j : Fin (n+1)) :
    (T.submatrix (duplicate i) (duplicate j)).permanent =
      2*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent := by
  rw [← per_reindex (T.submatrix (duplicate i) (duplicate j)) (slots i) (slots j)]
  rw [← double_duplicate four (T i j) (fun k => T i (j.succAbove k))
    (fun k => T (i.succAbove k) j) (T.submatrix i.succAbove j.succAbove)]
  apply congrArg Matrix.permanent
  ext (a|a) (b|b) : 2
  · fin_cases a <;> fin_cases b <;> rfl
  · fin_cases a <;> rfl
  · fin_cases b <;> rfl
  · rfl

def addRow {ι κ : Type*} [Fintype ι] (v : ι → R) (T : Matrix ι κ R) : Matrix (Option ι) κ R
  | none,j => ∑ i,v i*T i j
  | some i,j => T i j

theorem addRow_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → R) (T : Matrix ι (Option ι) R) :
    (addRow v T).permanent=∑ i,v i*(T.submatrix (duplicate i) id).permanent := by
  classical
  conv_lhs => rw [← permanent_transpose,Matrix.permanent]
  simp_rw [← permanent_transpose (T.submatrix _ _),Matrix.permanent,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  simp only [Fintype.prod_option,transpose_apply,submatrix_apply,id_eq,addRow,duplicate,
    Option.getD_none,Option.getD_some,Finset.sum_mul]
  apply sum_congr rfl; intro i _
  ring

/-- Both boundary vectors are dependent, with the lower corner determined by the same
two linear combinations.  The formula holds over the formal polynomial ring as well. -/
def dependent {ι : Type*} [Fintype ι] (v u : ι → R) (T : Matrix ι ι R) :
    Matrix (Option ι) (Option ι) R := addRow v (addRow u Tᵀ)ᵀ

theorem border_permanent {n : ℕ} (four : (4:R)=0) (u v : Fin (n+1) → R)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (dependent v u T).permanent=∑ i,∑ j,
      2*v i*u j*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent := by
  classical
  rw [dependent,addRow_expansion]
  apply sum_congr rfl; intro i _
  have col : (((addRow u Tᵀ)ᵀ).submatrix (duplicate i) id)ᵀ =
      addRow u (Tᵀ.submatrix id (duplicate i)) := by
    ext (x|x) j <;> rfl
  rw [← permanent_transpose,col,addRow_expansion,Finset.mul_sum]
  apply sum_congr rfl; intro j _
  have trans : ((Tᵀ.submatrix id (duplicate i)).submatrix (duplicate j) id) =
      (T.submatrix (duplicate i) (duplicate j))ᵀ := rfl
  rw [trans,permanent_transpose,duplicated_minor four]
  ring

#print axioms duplicated_minor
#print axioms border_permanent
end
end ModFourGrowth

namespace ModFourGrowth
open Matrix Equiv Finset
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Exact change in the permanent on moving the distinguished corner. -/
theorem corner_change (A : Matrix (Option ι) (Option ι) R) (c : R) :
    (A+single none none c).permanent=A.permanent+c*(A.submatrix some some).permanent := by
  classical
  simp only [Matrix.permanent,←Perm.decomposeOption.symm.sum_comp
    (fun σ : Perm (Option ι) => ∏ i, (A+single none none c : Matrix (Option ι) (Option ι) R) (σ i) i),
    ←Perm.decomposeOption.symm.sum_comp (fun σ : Perm (Option ι) => ∏ i,A (σ i) i),
    Fintype.sum_prod_type_right,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro τ _
  rw [Fintype.sum_option,Fintype.sum_option]
  have off (j : ι) : (∏ i,(A+single none none c : Matrix (Option ι) (Option ι) R) (Perm.decomposeOption.symm (some j,τ) i) i)=
      ∏ i,A (Perm.decomposeOption.symm (some j,τ) i) i := by
    apply prod_congr rfl
    rintro (_|i) _ <;> simp [Matrix.single,Perm.decomposeOption]
  rw [Finset.sum_congr rfl (fun j _ => off j)]
  simp only [Fintype.prod_option,Perm.decomposeOption_symm_of_none_apply,
    Option.map_none,Option.map_some,Matrix.add_apply,Matrix.single,Matrix.of_apply,
    reduceCtorEq, and_self,ite_true,ite_false,add_zero,submatrix_apply]
  ring

def corrected (w : ι → R) (T : Matrix ι ι R) :=
  dependent w (fun _ => 1) T + single none none (-2*∑ i,w i)

def halfMinors {n : ℕ} (w : Fin (n+1) → R) (T : Matrix (Fin (n+1)) (Fin (n+1)) R) :=
  (∑ i,∑ j,w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent) -
    (∑ i,w i)*T.permanent

theorem arrow_permanent {n : ℕ} (four : (4:R)=0) (w : Fin (n+1) → R)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (corrected w T).permanent=2*halfMinors w T := by
  rw [corrected,corner_change,border_permanent four]
  change _+(-2*∑ i,w i)*T.permanent=_
  simp only [halfMinors,mul_sub,mul_one]
  have sums : (∑ i,∑ j,2*w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent) =
      ∑ i, ∑ j, 2*(w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent) := by
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have extract : (∑ i, ∑ j, 2*(w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent)) =
      2*(∑ i, ∑ j, w i*(T i j)^2*(T.submatrix i.succAbove j.succAbove).permanent) := by simp [Finset.mul_sum]
  rw [sums,extract]
  ring

#print axioms corner_change
#print axioms arrow_permanent
end
end ModFourGrowth
