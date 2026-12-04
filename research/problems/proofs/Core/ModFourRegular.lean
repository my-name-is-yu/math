import Core.ModFourDC

namespace ModFourDC
open Module LinearMap
noncomputable section
variable {k E V : Type*} [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k E] in
/-- The polar form is nondegenerate in characteristic two as well. -/
theorem row_column_bound (T : E →ₗ[k] (Module.Dual k V × V))
    (null : ∀ x,(T x).1 (T x).2=0) :
    finrank k (LinearMap.range T) ≤ finrank k V := by
  let B := LinearMap.dualProd k V
  let W := LinearMap.range T
  have orth : W ≤ B.orthogonal W := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have eq := null (x+y)
    simp only [map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,null,zero_add,add_zero] at eq
    simpa [B,LinearMap.dualProd_apply_apply,add_comm] using eq
  have zero : LinearMap.ker B=⊥ := by
    exact LinearMap.separatingLeft_iff_ker_eq_bot.mp
      ((LinearMap.separatingLeft_dualProd k V).mpr (Module.Free.chooseBasis k V).eval_injective)
  have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) W
  rw [zero,inf_bot_eq] at dim
  simp [Module.finrank_prod,Subspace.dual_finrank_eq] at dim
  have mono := Submodule.finrank_mono orth
  change finrank k W ≤ finrank k V
  omega

/-- Numeric bridge for the normalized regular pencil. The second hypothesis is the
bounded-rank space input; both the field and the characteristic are arbitrary. -/
theorem regular_size {n : ℕ} (hn : 2≤n)
    (T : Sq n k →ₗ[k] (Module.Dual k V × V)) (null : ∀ x,(T x).1 (T x).2=0)
    (bounded : finrank k (LinearMap.ker T) ≤ n*(n-2)) :
    2*n+1 ≤ finrank k V+1 := by
  have a := row_column_bound T null
  have b := T.finrank_range_add_finrank_ker
  have card : finrank k (Sq n k)=n*n := by simp [Sq,Module.finrank_matrix]
  rw [card] at b
  have ar : n*(n-2)+2*n=n*n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp; ring
  omega

def minorsZero (A : Sq n k) := ∀ i k' j l, A i j * A k' l=A i l * A k' j

/-- Elementary rank-one case of Flanders, including the field with two elements. -/
theorem rank_one_space {n : ℕ} (H : Submodule k (Sq n k))
    (hz : ∀ A ∈ H,minorsZero A) : finrank k H≤n := by
  classical
  by_cases allzero : ∀ A ∈ H,∀ i j,A i j=0
  · have hbot : H=⊥ := by
      apply le_bot_iff.mp
      intro A ha; change A=0; ext i j; exact allzero A ha i j
    subst H; simp
  push Not at allzero
  obtain ⟨A,ha,i0,j0,a⟩ := allzero
  have polar (B : Sq n k) (hb : B∈H) (C : Sq n k) (hc : C∈H) (i j : Fin n) :
      B i0 j0*C i j+C i0 j0*B i j = B i0 j*C i j0 + C i0 j*B i j0 := by
    have h := hz _ (H.add_mem hb hc) i0 i j0 j
    simp only [Matrix.add_apply] at h
    linear_combination h-(hz B hb i0 i j0 j)-(hz C hc i0 i j0 j)
  let row : H →ₗ[k] (Fin n → k) :=
    { toFun := fun B j => B.val i0 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let col : H →ₗ[k] (Fin n → k) :=
    { toFun := fun B i => B.val i j0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  by_cases inj : Function.Injective row
  · simpa using LinearMap.finrank_le_finrank_of_injective inj
  have ex : ∃ B : H,row B=0 ∧ B≠0 := by
    by_contra! h; apply inj; apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr h
  obtain ⟨B,hb0,bnz⟩ := ex
  have br (j : Fin n) : B.val i0 j=0 := congrFun hb0 j
  have bcol : ∃ i,B.val i j0≠0 := by
    by_contra! no; apply bnz; apply Subtype.ext; ext i j
    have eq := polar A ha B.val B.property i j
    simp [br,no] at eq
    exact eq.resolve_left a
  obtain ⟨b,bb⟩ := bcol
  have injcol : Function.Injective col := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro C hc
    have cc (i : Fin n) : C.val i j0=0 := congrFun hc i
    have cr (j : Fin n) : C.val i0 j=0 := by
      have eq := polar B.val B.property C.val C.property b j
      simp [br,cc] at eq
      exact eq.resolve_right bb
    apply Subtype.ext; ext i j
    have eq := polar A ha C.val C.property i j
    simp [cr,cc] at eq
    exact eq.resolve_left a
  simpa using LinearMap.finrank_le_finrank_of_injective injcol

theorem three_regular_bound (T : Sq 3 k →ₗ[k] (Module.Dual k V × V))
    (null : ∀ x,(T x).1 (T x).2=0) (singular : ∀ x ∈ LinearMap.ker T,minorsZero x) :
    7 ≤ finrank k V+1 :=
  regular_size (by decide : 2≤3) T null (by simpa using rank_one_space _ singular)

#print axioms rank_one_space
#print axioms three_regular_bound
#print axioms row_column_bound
#print axioms regular_size
end
end ModFourDC
